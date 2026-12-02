/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Complete zero-Mathlib, zero-Classical.choice, zero-sorry, zero-native_decide Lean 4.35.0
formalization of:
  1. Theorem 5.10 (matching dual upper bound): `SA_{R1}(7) ≤ 4` and `SA_{R1}(7m) ≤ 4m`.
  2. Theorem 5.11 (closing the final open theorem in `grok-dossier/lean-coverage/coverage.tsv`):
     - Ordinary linear inequality at `N = 15`: `2 Q - 9 S ≤ 68 * scale`;
     - Single negative direction `z = (60, -7, …, -7)` refuting every point on the linear-optimal
       face `7 S = 60 * scale` (`zᵀ M z ≤ -44 * scale < 0`);
     - Schur-complement onset gap: `2 S ≤ 17 * scale` (`G(15) ≤ 17/2 < 60/7 = F(15)`);
     - Center-weighted PSD cut at `N = 15`: `51 S ≤ 433 * scale` (`G(15) ≤ 433/51`);
     - Seven strict PSD induction seeds `N = 15..21` (`7 S < 4 N * scale`);
     - Interval restriction & induction proving `G(N) < 4 N / 7 = F(N)` for EVERY `N ≥ 15`;
     - Universal modular PSD lower construction (`modX q, modY q`) for EVERY `N ≥ 1` and odd
       `q ≥ 7` with `N ≤ 2 q`, proved both `FirstLiftFeasible` AND `MomentPSD` via exact
       Cauchy–Schwarz sum-of-squares `q · zᵀ M z ≥ (2 q z₀ + (q + 1) T)² ≥ 0`, yielding
       `G(N) ≥ 4 N / 7` for `N ≤ 14` (`q = 7`), `G(15) ≥ 25/3` (`q = 9`), and
       `G(N) ≥ N/2 + N/(2q)` for all `N ≥ 15`.
-/
import Neon4Erdos142.PsdSeparationData

namespace Neon4Erdos142

/-! ### 1. Exact integer sums over `[0, N)` -/

def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Int} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (f g : Nat → Int) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumRange (fun i => f i * c) n = sumRange f n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.add_mul]

theorem sumRange_const (c : Int) (n : Nat) :
    sumRange (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    push_cast
    rw [Int.add_mul, Int.one_mul]

theorem sumRange_zero (n : Nat) : sumRange (fun _ => (0 : Int)) n = 0 := by
  rw [sumRange_const]; simp

theorem sumRange_nonneg {f : Nat → Int} {n : Nat} (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRange f n := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_split (f : Nat → Int) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [← Nat.add_assoc, sumRange, sumRange, ih]
    omega

theorem sumRange_swap (f : Nat → Nat → Int) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
    sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumRange]
    have hz : sumRange (fun _ => (0 : Int)) n = 0 := sumRange_zero n
    exact hz.symm
  | succ k ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

theorem sumRange_spike (v : Nat) (c : Int) (n : Nat) (hv : v < n) :
    sumRange (fun i => if i = v then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hkv : k = v
    · have h0 : sumRange (fun i => if i = v then c else 0) k = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
          have hne : i ≠ v := by omega
          simp [hne])]
        exact sumRange_zero k
      rw [h0, Int.zero_add]; simp [hkv]
    · simp [ih (by omega), hkv]

def sumStrictPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange (fun i => sumRange (fun j => if i < j then f i j else 0) N) N

def sumAllPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange (fun i => sumRange (fun j => f i j) N) N

theorem sumAllPairs_split_symm (N : Nat) (f : Nat → Nat → Int)
    (hsym : ∀ i < N, ∀ j < N, f i j = f j i) :
    sumAllPairs N f = sumRange (fun i => f i i) N + 2 * sumStrictPairs N f := by
  have hgt_eq_lt :
      sumRange (fun i => sumRange (fun j => if j < i then f i j else 0) N) N =
      sumStrictPairs N f := by
    rw [sumRange_swap (fun i j => if j < i then f i j else 0) N N]
    unfold sumStrictPairs
    apply sumRange_congr; intro j hj
    apply sumRange_congr; intro i hi
    split
    · exact hsym i hi j hj
    · rfl
  have hcell : ∀ i < N,
      sumRange (fun j => f i j) N =
      f i i + sumRange (fun j => if i < j then f i j else 0) N +
      sumRange (fun j => if j < i then f i j else 0) N := by
    intro i hi
    have hdiag : sumRange (fun j => if j = i then f i i else 0) N = f i i :=
      sumRange_spike i (f i i) N hi
    have hpart : sumRange (fun j => f i j) N =
        sumRange (fun j => (if j = i then f i i else 0) +
          ((if i < j then f i j else 0) + (if j < i then f i j else 0))) N := by
      apply sumRange_congr; intro j _
      by_cases h1 : j = i
      · subst h1; simp
      · by_cases h2 : i < j
        · have h3 : ¬ j < i := by omega
          simp [h1, h2, h3]
        · have h3 : j < i := by omega
          simp [h1, h2, h3]
    rw [hpart, sumRange_add, sumRange_add, hdiag]
    omega
  unfold sumAllPairs
  rw [sumRange_congr hcell, sumRange_add, sumRange_add, hgt_eq_lt]
  change sumRange (fun i => f i i) N + sumStrictPairs N f + sumStrictPairs N f = _
  omega

/-! ### 2. Full First-Lift Sherali–Adams Model and Positive Semidefinite Moment Matrix -/

structure FirstLiftFeasible (N : Nat) (scale : Int) (x : Nat → Int) (y : Nat → Nat → Int) : Prop where
  scale_pos : 0 < scale
  symm : ∀ i < N, ∀ j < N, y i j = y j i
  diag : ∀ i < N, y i i = x i
  x_nonneg : ∀ i < N, 0 ≤ x i
  x_le : ∀ i < N, x i ≤ scale
  y_nonneg : ∀ i < N, ∀ j < N, 0 ≤ y i j
  y_le : ∀ i < N, ∀ j < N, y i j ≤ scale
  pair_le_left : ∀ i < N, ∀ j < N, y i j ≤ x i
  pair_le_right : ∀ i < N, ∀ j < N, y i j ≤ x j
  pair_lower : ∀ i < N, ∀ j < N, x i + x j - y i j ≤ scale
  ap_base : ∀ a d : Nat, 1 ≤ d → a + 2 * d < N →
    x a + x (a + d) + x (a + 2 * d) ≤ 2 * scale
  ap_times : ∀ a d j : Nat, 1 ≤ d → a + 2 * d < N → j < N →
    y a j + y (a + d) j + y (a + 2 * d) j - 2 * x j ≤ 0
  ap_compl : ∀ a d j : Nat, 1 ≤ d → a + 2 * d < N → j < N →
    (x a + x (a + d) + x (a + 2 * d)) + 2 * x j -
    (y a j + y (a + d) j + y (a + 2 * d) j) ≤ 2 * scale

def quadForm (N : Nat) (scale : Int) (x : Nat → Int) (y : Nat → Nat → Int)
    (z0 : Int) (z : Nat → Int) : Int :=
  z0 * z0 * scale + 2 * z0 * sumRange (fun i => z i * x i) N +
  sumAllPairs N (fun i j => z i * z j * y i j)

def MomentPSD (N : Nat) (scale : Int) (x : Nat → Int) (y : Nat → Nat → Int) : Prop :=
  ∀ z0 : Int, ∀ z : Nat → Int, 0 ≤ quadForm N scale x y z0 z

def massS (N : Nat) (x : Nat → Int) : Int := sumRange x N
def massQ (N : Nat) (y : Nat → Nat → Int) : Int := sumAllPairs N y

theorem massQ_eq_S_add_two_pairs {N : Nat} {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible N scale x y) :
    massQ N y = massS N x + 2 * sumStrictPairs N y := by
  unfold massQ massS
  rw [sumAllPairs_split_symm N y hF.symm]
  rw [sumRange_congr (fun i hi => hF.diag i hi)]

theorem schur_complement_of_psd {N : Nat} {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible N scale x y) (hP : MomentPSD N scale x y) :
    massS N x * massS N x ≤ scale * massQ N y := by
  have hq := hP (-massS N x) (fun _ => scale)
  unfold quadForm at hq
  have h1 : sumRange (fun i => scale * x i) N = scale * massS N x :=
    sumRange_mul_left scale x N
  have h2 : sumAllPairs N (fun i j => scale * scale * y i j) = scale * scale * massQ N y := by
    unfold sumAllPairs massQ
    rw [sumRange_congr (fun i _ => sumRange_mul_left (scale * scale) (fun j => y i j) N)]
    exact sumRange_mul_left (scale * scale) (fun i => sumRange (fun j => y i j) N) N
  rw [h1, h2] at hq
  have hfact : scale * (scale * massQ N y - massS N x * massS N x) =
      (-massS N x) * (-massS N x) * scale + 2 * (-massS N x) * (scale * massS N x) +
      scale * scale * massQ N y := by
    rw [Int.neg_mul_neg, Int.mul_sub]
    have ha : 2 * (-massS N x) * (scale * massS N x) = -(2 * (scale * (massS N x * massS N x))) := by
      have h' : (-massS N x) * (scale * massS N x) = -(scale * (massS N x * massS N x)) := by
        rw [Int.neg_mul, Int.mul_left_comm]
      rw [Int.mul_assoc, h', Int.mul_neg]
    have hb : massS N x * massS N x * scale = scale * (massS N x * massS N x) := Int.mul_comm ..
    have hc : scale * (scale * massQ N y) = scale * scale * massQ N y := (Int.mul_assoc ..).symm
    rw [ha, hb, hc]; omega
  rw [← hfact] at hq
  have hpos := hF.scale_pos
  by_cases hle : massS N x * massS N x ≤ scale * massQ N y
  · exact hle
  · exfalso
    have hlt : scale * massQ N y - massS N x * massS N x < 0 := by omega
    have hmul := Int.mul_lt_mul_of_pos_left hlt hpos
    simp at hmul
    omega

theorem firstLift_restrict {N off m : Nat} (hoff : off + m ≤ N)
    {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible N scale x y) :
    FirstLiftFeasible m scale (fun i => x (off + i)) (fun i j => y (off + i) (off + j)) where
  scale_pos := hF.scale_pos
  symm := fun i hi j hj => hF.symm (off + i) (by omega) (off + j) (by omega)
  diag := fun i hi => hF.diag (off + i) (by omega)
  x_nonneg := fun i hi => hF.x_nonneg (off + i) (by omega)
  x_le := fun i hi => hF.x_le (off + i) (by omega)
  y_nonneg := fun i hi j hj => hF.y_nonneg (off + i) (by omega) (off + j) (by omega)
  y_le := fun i hi j hj => hF.y_le (off + i) (by omega) (off + j) (by omega)
  pair_le_left := fun i hi j hj => hF.pair_le_left (off + i) (by omega) (off + j) (by omega)
  pair_le_right := fun i hi j hj => hF.pair_le_right (off + i) (by omega) (off + j) (by omega)
  pair_lower := fun i hi j hj => hF.pair_lower (off + i) (by omega) (off + j) (by omega)
  ap_base := fun a d hd hlt => by
    have h := hF.ap_base (off + a) d hd (by omega)
    simpa [Nat.add_assoc] using h
  ap_times := fun a d j hd hlt hj => by
    have h := hF.ap_times (off + a) d (off + j) hd (by omega) (by omega)
    simpa [Nat.add_assoc] using h
  ap_compl := fun a d j hd hlt hj => by
    have h := hF.ap_compl (off + a) d (off + j) hd (by omega) (by omega)
    simpa [Nat.add_assoc] using h

private theorem sumRange_pad_zero (off m N : Nat) (hoff : off + m ≤ N) (g : Nat → Int) :
    sumRange (fun i => if off ≤ i ∧ i < off + m then g (i - off) else 0) N =
    sumRange g m := by
  have hN : N = (off + m) + (N - (off + m)) := by omega
  rw [hN, sumRange_split]
  have htail : sumRange (fun i => if off ≤ off + m + i ∧ off + m + i < off + m then g (off + m + i - off) else 0) (N - (off + m)) = 0 := by
    rw [sumRange_congr (g := fun _ => 0) (fun i _ => by
      have hf : ¬ (off ≤ off + m + i ∧ off + m + i < off + m) := by omega
      simp [hf])]
    exact sumRange_zero _
  rw [htail, Int.add_zero, sumRange_split]
  have hhead : sumRange (fun i => if off ≤ i ∧ i < off + m then g (i - off) else 0) off = 0 := by
    rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
      have hf : ¬ (off ≤ i ∧ i < off + m) := by omega
      simp [hf])]
    exact sumRange_zero _
  rw [hhead, Int.zero_add]
  apply sumRange_congr; intro i hi
  have hc : off ≤ off + i ∧ off + i < off + m := by omega
  simp [hc]

theorem momentPSD_restrict {N off m : Nat} (hoff : off + m ≤ N)
    {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hP : MomentPSD N scale x y) :
    MomentPSD m scale (fun i => x (off + i)) (fun i j => y (off + i) (off + j)) := by
  intro z0 z
  let Z : Nat → Int := fun i => if off ≤ i ∧ i < off + m then z (i - off) else 0
  have hq := hP z0 Z
  unfold quadForm at hq ⊢
  have hlin : sumRange (fun i => Z i * x i) N = sumRange (fun i => z i * x (off + i)) m := by
    rw [sumRange_congr (g := fun i => if off ≤ i ∧ i < off + m then z (i - off) * x (off + (i - off)) else 0) (fun i _ => by
      dsimp only [Z]
      by_cases hc : off ≤ i ∧ i < off + m
      · have heq : off + (i - off) = i := by omega
        simp [hc, heq]
      · simp [hc])]
    exact sumRange_pad_zero off m N hoff (fun i => z i * x (off + i))
  have hquad : sumAllPairs N (fun i j => Z i * Z j * y i j) =
      sumAllPairs m (fun i j => z i * z j * y (off + i) (off + j)) := by
    unfold sumAllPairs
    have hinner : ∀ i < N, sumRange (fun j => Z i * Z j * y i j) N =
        if off ≤ i ∧ i < off + m then
          sumRange (fun j => z (i - off) * z j * y (off + (i - off)) (off + j)) m
        else 0 := by
      intro i _
      dsimp only [Z]
      by_cases hci : off ≤ i ∧ i < off + m
      · simp only [hci]
        have heqi : off + (i - off) = i := by omega
        rw [sumRange_congr (g := fun j => if off ≤ j ∧ j < off + m then z (i - off) * z (j - off) * y (off + (i - off)) (off + (j - off)) else 0) (fun j _ => by
          by_cases hcj : off ≤ j ∧ j < off + m
          · have heqj : off + (j - off) = j := by omega
            simp [hcj, heqi, heqj]
          · simp [hcj])]
        exact sumRange_pad_zero off m N hoff (fun j => z (i - off) * z j * y (off + (i - off)) (off + j))
      · simp only [hci]
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by simp)]
        exact sumRange_zero N
    rw [sumRange_congr hinner]
    exact sumRange_pad_zero off m N hoff (fun i => sumRange (fun j => z i * z j * y (off + i) (off + j)) m)
  rw [hlin, hquad] at hq
  exact hq

/-! ### 3. Depth-9 Binary Tree Accumulator for Fast Kernel Verification -/

inductive Tree where
  | zero : Tree
  | leaf (v : Int) : Tree
  | node (l r : Tree) : Tree

def Tree.get : Tree → Nat → Nat → Int
  | .zero, _, _ => 0
  | .leaf v, _, _ => v
  | .node l _, 0, _ => l.get 0 0
  | .node l r, d + 1, k =>
    if k % 2 = 0 then l.get d (k / 2) else r.get d (k / 2)

def Tree.add : Tree → Nat → Nat → Int → Tree
  | .zero, 0, _, v => .leaf v
  | .leaf u, 0, _, v => .leaf (u + v)
  | .node l _, 0, _, v => .leaf (l.get 0 0 + v)
  | .zero, d + 1, k, v =>
    if k % 2 = 0 then .node (Tree.zero.add d (k / 2) v) .zero
    else .node .zero (Tree.zero.add d (k / 2) v)
  | .leaf u, d + 1, k, v =>
    if k % 2 = 0 then .node ((Tree.leaf u).add d (k / 2) v) (.leaf u)
    else .node (.leaf u) ((Tree.leaf u).add d (k / 2) v)
  | .node l r, d + 1, k, v =>
    if k % 2 = 0 then .node (l.add d (k / 2) v) r
    else .node l (r.add d (k / 2) v)

theorem Tree.get_zero (d k : Nat) : Tree.zero.get d k = 0 := rfl

theorem Tree.get_add (t : Tree) (d k j : Nat) (v : Int) (hk : k < 2 ^ d) (hj : j < 2 ^ d) :
    (t.add d k v).get d j = t.get d j + (if j = k then v else 0) := by
  induction d generalizing t k j with
  | zero =>
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hk0; subst hj0
    cases t <;> simp [Tree.add, Tree.get]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have hk' : k / 2 < 2 ^ d := by omega
    have hj' : j / 2 < 2 ^ d := by omega
    cases t with
    | zero =>
      dsimp only [Tree.add]
      by_cases hkm : k % 2 = 0 <;> by_cases hjm : j % 2 = 0 <;>
        simp only [hkm, hjm, ↓reduceIte, Tree.get]
      · rw [ih Tree.zero (k / 2) (j / 2) hk' hj']
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff, Tree.get_zero]
      · have hne : j ≠ k := by omega
        simp [hne]
      · have hne : j ≠ k := by omega
        simp [hne]
      · rw [ih Tree.zero (k / 2) (j / 2) hk' hj']
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff, Tree.get_zero]
    | leaf u =>
      dsimp only [Tree.add]
      by_cases hkm : k % 2 = 0 <;> by_cases hjm : j % 2 = 0 <;>
        simp only [hkm, hjm, ↓reduceIte, Tree.get]
      · rw [ih (Tree.leaf u) (k / 2) (j / 2) hk' hj']
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff, Tree.get]
      · have hne : j ≠ k := by omega
        simp [hne]
      · have hne : j ≠ k := by omega
        simp [hne]
      · rw [ih (Tree.leaf u) (k / 2) (j / 2) hk' hj']
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff, Tree.get]
    | node l r =>
      dsimp only [Tree.add]
      by_cases hkm : k % 2 = 0 <;> by_cases hjm : j % 2 = 0 <;>
        simp only [hkm, hjm, ↓reduceIte, Tree.get]
      · rw [ih l (k / 2) (j / 2) hk' hj']
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff]
      · have hne : j ≠ k := by omega
        simp [hne]
      · have hne : j ≠ k := by omega
        simp [hne]
      · rw [ih r (k / 2) (j / 2) hk' hj']
        have hiff : j / 2 = k / 2 ↔ j = k := by omega
        simp [hiff]

def varSingle (i : Nat) : Nat := i
def varPair (N i j : Nat) : Nat := N + i * N + j

def varVal (N : Nat) (x : Nat → Int) (y : Nat → Nat → Int) (idx : Nat) : Int :=
  if idx < N then x idx
  else
    let rem := idx - N
    y (rem / N) (rem % N)

def evalTree (t : Tree) (val : Nat → Int) (M : Nat) : Int :=
  sumRange (fun idx => t.get 9 idx * val idx) M

theorem evalTree_add (t : Tree) (val : Nat → Int) (M k : Nat) (v : Int)
    (hM : M ≤ 512) (hk : k < M) :
    evalTree (t.add 9 k v) val M = evalTree t val M + v * val k := by
  unfold evalTree
  have hpow : (512 : Nat) = 2 ^ 9 := by decide
  have hk9 : k < 2 ^ 9 := by omega
  have hcongr : sumRange (fun idx => (t.add 9 k v).get 9 idx * val idx) M =
      sumRange (fun idx => t.get 9 idx * val idx + (if idx = k then v * val k else 0)) M := by
    apply sumRange_congr; intro idx hidx
    rw [Tree.get_add t 9 k idx v hk9 (by omega)]
    split
    · rename_i heq; subst heq; rw [Int.add_mul]
    · simp
  rw [hcongr, sumRange_add, sumRange_spike k (v * val k) M hk]

/-! ### 4. Sparse Ordinary Rows and O(1)-PSD-Cut Symbolic Soundness -/

def addTerms (t : Tree) (terms : List (Nat × Int)) : Tree :=
  terms.foldl (fun acc (idx, c) => acc.add 9 idx c) t

def evalTerms (val : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (idx, c) :: rest => c * val idx + evalTerms val rest

theorem evalTree_addTerms (t : Tree) (val : Nat → Int) (M : Nat) (hM : M ≤ 512)
    (terms : List (Nat × Int)) (hb : ∀ p ∈ terms, p.1 < M) :
    evalTree (addTerms t terms) val M = evalTree t val M + evalTerms val terms := by
  induction terms generalizing t with
  | nil => simp [addTerms, evalTerms]
  | cons hd tl ih =>
    rcases hd with ⟨idx, c⟩
    have hidx : idx < M := hb (idx, c) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 < M := fun p hp => hb p (List.mem_cons_of_mem _ hp)
    have hstep : addTerms t ((idx, c) :: tl) = addTerms (t.add 9 idx c) tl := rfl
    rw [hstep, evalTerms, ih (t.add 9 idx c) htl, evalTree_add t val M idx c hM hidx]
    omega

def pairIdx (N a b : Nat) : Nat :=
  if a = b then varSingle a
  else if a < b then varPair N a b
  else varPair N b a

theorem varVal_single {N i : Nat} (hi : i < N) (x : Nat → Int) (y : Nat → Nat → Int) :
    varVal N x y (varSingle i) = x i := by
  simp [varVal, varSingle, hi]

theorem varVal_pair_lt {N i j : Nat} (_hi : i < N) (hj : j < N) (_hij : i < j)
    (x : Nat → Int) (y : Nat → Nat → Int) :
    varVal N x y (varPair N i j) = y i j := by
  have hge : ¬ varPair N i j < N := by unfold varPair; omega
  have hsub : varPair N i j - N = i * N + j := by unfold varPair; omega
  have hdiv : (i * N + j) / N = i := by
    have hcomm : i * N + j = j + N * i := by rw [Nat.mul_comm]; omega
    rw [hcomm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj]; omega
  have hmod : (i * N + j) % N = j := by
    have hcomm : i * N + j = j + N * i := by rw [Nat.mul_comm]; omega
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp [varVal, hge, hsub, hdiv, hmod]

theorem varVal_pairIdx {N a b : Nat} (ha : a < N) (hb : b < N)
    {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible N scale x y) :
    varVal N x y (pairIdx N a b) = y a b := by
  unfold pairIdx
  split
  · rename_i heq; subst heq; rw [varVal_single ha, hF.diag a ha]
  · split
    · rename_i hlt; exact varVal_pair_lt ha hb hlt x y
    · rename_i hne hnot
      have hgt : b < a := by omega
      rw [varVal_pair_lt hb ha hgt x y, hF.symm b hb a ha]

theorem pairIdx_lt {N a b : Nat} (ha : a < N) (hb : b < N) :
    pairIdx N a b < N + N * N := by
  unfold pairIdx varSingle varPair
  split
  · omega
  · split
    · have : a * N + N ≤ N * N := by
        have := Nat.mul_le_mul_right N (show a + 1 ≤ N by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega
    · have : b * N + N ≤ N * N := by
        have := Nat.mul_le_mul_right N (show b + 1 ≤ N by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      omega

def rowTerms (N : Nat) : RowKind → List (Nat × Int)
  | .lowerSingle i => [(varSingle i, -1)]
  | .upperSingle i => [(varSingle i, 1)]
  | .lowerPair i j => [(pairIdx N i j, -1)]
  | .upperPair i j => [(pairIdx N i j, 1)]
  | .pairLeLeft i j => [(pairIdx N i j, 1), (varSingle i, -1)]
  | .pairLeRight i j => [(pairIdx N i j, 1), (varSingle j, -1)]
  | .pairLower i j => [(varSingle i, 1), (varSingle j, 1), (pairIdx N i j, -1)]
  | .apBase a d => [(varSingle a, 1), (varSingle (a + d), 1), (varSingle (a + 2 * d), 1)]
  | .apTimes a d j =>
      [(pairIdx N a j, 1), (pairIdx N (a + d) j, 1), (pairIdx N (a + 2 * d) j, 1), (varSingle j, -2)]
  | .apCompl a d j =>
      [(varSingle a, 1), (varSingle (a + d), 1), (varSingle (a + 2 * d), 1), (varSingle j, 2),
       (pairIdx N a j, -1), (pairIdx N (a + d) j, -1), (pairIdx N (a + 2 * d) j, -1)]

def rowRhs : RowKind → Int
  | .lowerSingle _ => 0
  | .upperSingle _ => 1
  | .lowerPair _ _ => 0
  | .upperPair _ _ => 1
  | .pairLeLeft _ _ => 0
  | .pairLeRight _ _ => 0
  | .pairLower _ _ => 1
  | .apBase _ _ => 2
  | .apTimes _ _ _ => 0
  | .apCompl _ _ _ => 2

def rowValid (N : Nat) : RowKind → Bool
  | .lowerSingle i => decide (i < N)
  | .upperSingle i => decide (i < N)
  | .lowerPair i j => decide (i < j && j < N)
  | .upperPair i j => decide (i < j && j < N)
  | .pairLeLeft i j => decide (i < j && j < N)
  | .pairLeRight i j => decide (i < j && j < N)
  | .pairLower i j => decide (i < j && j < N)
  | .apBase a d => decide (1 ≤ d && a + 2 * d < N)
  | .apTimes a d j => decide (1 ≤ d && a + 2 * d < N && j < N)
  | .apCompl a d j => decide (1 ≤ d && a + 2 * d < N && j < N)

theorem row_sound {N : Nat} {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible N scale x y) {r : RowKind} (hv : rowValid N r = true) :
    evalTerms (varVal N x y) (rowTerms N r) ≤ rowRhs r * scale := by
  cases r with
  | lowerSingle i =>
    have hi : i < N := of_decide_eq_true hv
    simp only [rowTerms, evalTerms, rowRhs, varVal_single hi]
    have := hF.x_nonneg i hi; omega
  | upperSingle i =>
    have hi : i < N := of_decide_eq_true hv
    simp only [rowTerms, evalTerms, rowRhs, varVal_single hi]
    have := hF.x_le i hi; omega
  | lowerPair i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_pairIdx hi h.2 hF]
    have := hF.y_nonneg i hi j h.2; omega
  | upperPair i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_pairIdx hi h.2 hF]
    have := hF.y_le i hi j h.2; omega
  | pairLeLeft i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_pairIdx hi h.2 hF, varVal_single hi]
    have := hF.pair_le_left i hi j h.2; omega
  | pairLeRight i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_pairIdx hi h.2 hF, varVal_single h.2]
    have := hF.pair_le_right i hi j h.2; omega
  | pairLower i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hi : i < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_pairIdx hi h.2 hF, varVal_single hi, varVal_single h.2]
    have := hF.pair_lower i hi j h.2; omega
  | apBase a d =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : a < N := by omega
    have had : a + d < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_single ha, varVal_single had, varVal_single h.2]
    have := hF.ap_base a d h.1 h.2; omega
  | apTimes a d j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : a < N := by omega
    have had : a + d < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_pairIdx ha h.2 hF, varVal_pairIdx had h.2 hF,
      varVal_pairIdx h.1.2 h.2 hF, varVal_single h.2]
    have := hF.ap_times a d j h.1.1 h.1.2 h.2; omega
  | apCompl a d j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : a < N := by omega
    have had : a + d < N := by omega
    simp only [rowTerms, evalTerms, rowRhs, varVal_single ha, varVal_single had, varVal_single h.1.2,
      varVal_single h.2, varVal_pairIdx ha h.2 hF, varVal_pairIdx had h.2 hF, varVal_pairIdx h.1.2 h.2 hF]
    have := hF.ap_compl a d j h.1.1 h.1.2 h.2; omega

theorem rowTerms_bound {N : Nat} {r : RowKind} (hv : rowValid N r = true) :
    ∀ p ∈ rowTerms N r, p.1 < N + N * N := by
  have hs : ∀ i < N, varSingle i < N + N * N := fun i hi => by unfold varSingle; omega
  cases r with
  | lowerSingle i =>
    have hi : i < N := of_decide_eq_true hv
    intro p hp; simp [rowTerms] at hp; rw [hp]; exact hs i hi
  | upperSingle i =>
    have hi : i < N := of_decide_eq_true hv
    intro p hp; simp [rowTerms] at hp; rw [hp]; exact hs i hi
  | lowerPair i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rw [hp]; exact pairIdx_lt (by omega) h.2
  | upperPair i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rw [hp]; exact pairIdx_lt (by omega) h.2
  | pairLeLeft i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rcases hp with rfl | rfl
    · exact pairIdx_lt (by omega) h.2
    · exact hs i (by omega)
  | pairLeRight i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rcases hp with rfl | rfl
    · exact pairIdx_lt (by omega) h.2
    · exact hs j h.2
  | pairLower i j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rcases hp with rfl | rfl | rfl
    · exact hs i (by omega)
    · exact hs j h.2
    · exact pairIdx_lt (by omega) h.2
  | apBase a d =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rcases hp with rfl | rfl | rfl
    · exact hs a (by omega)
    · exact hs (a + d) (by omega)
    · exact hs (a + 2 * d) h.2
  | apTimes a d j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rcases hp with rfl | rfl | rfl | rfl
    · exact pairIdx_lt (by omega) h.2
    · exact pairIdx_lt (by omega) h.2
    · exact pairIdx_lt h.1.2 h.2
    · exact hs j h.2
  | apCompl a d j =>
    have h := of_decide_eq_true hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro p hp; simp [rowTerms] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs a (by omega)
    · exact hs (a + d) (by omega)
    · exact hs (a + 2 * d) h.1.2
    · exact hs j h.2
    · exact pairIdx_lt (by omega) h.2
    · exact pairIdx_lt (by omega) h.2
    · exact pairIdx_lt h.1.2 h.2

def scaleTerms (w : Int) (terms : List (Nat × Int)) : List (Nat × Int) :=
  terms.map fun (idx, c) => (idx, w * c)

theorem evalTerms_scale (val : Nat → Int) (w : Int) (terms : List (Nat × Int)) :
    evalTerms val (scaleTerms w terms) = w * evalTerms val terms := by
  induction terms with
  | nil => simp [scaleTerms, evalTerms]
  | cons hd tl ih =>
    rcases hd with ⟨idx, c⟩
    have hstep : scaleTerms w ((idx, c) :: tl) = (idx, w * c) :: scaleTerms w tl := rfl
    rw [hstep, evalTerms, evalTerms, ih, Int.mul_add, Int.mul_assoc]

def accumOrd (N : Nat) (cert : List (RowKind × Int)) : Tree × Int :=
  cert.foldl (fun (acc, rhs) (r, w) =>
    (addTerms acc (scaleTerms w (rowTerms N r)), rhs + w * rowRhs r)) (.zero, 0)

private theorem accumOrd_sound {N : Nat} {scale : Int}
    {x : Nat → Int} {y : Nat → Nat → Int}
    (hN : N + N * N ≤ 512)
    (hF : FirstLiftFeasible N scale x y)
    (cert : List (RowKind × Int))
    (hrows : ∀ p ∈ cert, 0 ≤ p.2 ∧ rowValid N p.1 = true) :
    let res := accumOrd N cert
    evalTree res.1 (varVal N x y) (N + N * N) ≤ res.2 * scale := by
  suffices h : ∀ (acc : Tree) (rhs0 : Int) (cs : List (RowKind × Int)),
      (∀ p ∈ cs, 0 ≤ p.2 ∧ rowValid N p.1 = true) →
      evalTree acc (varVal N x y) (N + N * N) ≤ rhs0 * scale →
      let res := cs.foldl (fun (a, r0) (r, w) =>
        (addTerms a (scaleTerms w (rowTerms N r)), r0 + w * rowRhs r)) (acc, rhs0)
      evalTree res.1 (varVal N x y) (N + N * N) ≤ res.2 * scale by
    apply h .zero 0 cert hrows
    unfold evalTree
    rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by simp [Tree.get_zero]), sumRange_zero]
    simp
  intro acc rhs0 cs
  induction cs generalizing acc rhs0 with
  | nil => intro _ hle; exact hle
  | cons hd tl ih =>
    intro hcs hle
    rcases hd with ⟨r, w⟩
    have hhd := hcs (r, w) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, 0 ≤ p.2 ∧ rowValid N p.1 = true :=
      fun p hp => hcs p (List.mem_cons_of_mem _ hp)
    have hb_scaled : ∀ p ∈ scaleTerms w (rowTerms N r), p.1 < N + N * N := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact rowTerms_bound hhd.2 q hq
    have hrow := row_sound hF hhd.2
    have hmul : w * evalTerms (varVal N x y) (rowTerms N r) ≤ w * (rowRhs r * scale) :=
      Int.mul_le_mul_of_nonneg_left hrow hhd.1
    have hstep : evalTree (addTerms acc (scaleTerms w (rowTerms N r))) (varVal N x y) (N + N * N) ≤
        (rhs0 + w * rowRhs r) * scale := by
      rw [evalTree_addTerms acc (varVal N x y) (N + N * N) hN _ hb_scaled, evalTerms_scale]
      rw [Int.add_mul, Int.mul_assoc]
      omega
    exact ih _ _ htl hstep

private theorem evalTree_grid_eq (N : Nat) (t : Tree) (x : Nat → Int) (y : Nat → Nat → Int)
    (fS : Nat → Int) (fP : Nat → Nat → Int)
    (hS : ∀ i < N, t.get 9 (varSingle i) = fS i)
    (hP : ∀ i < N, ∀ j < N, t.get 9 (varPair N i j) = if i < j then fP i j else 0) :
    evalTree t (varVal N x y) (N + N * N) =
      sumRange (fun i => fS i * x i) N + sumStrictPairs N (fun i j => fP i j * y i j) := by
  unfold evalTree
  rw [sumRange_split]
  have h1 : sumRange (fun idx => t.get 9 idx * varVal N x y idx) N =
      sumRange (fun i => fS i * x i) N := by
    apply sumRange_congr; intro i hi
    have hs : t.get 9 i = fS i := hS i hi
    have hv : varVal N x y i = x i := varVal_single hi x y
    rw [hs, hv]
  have h2 : sumRange (fun k => t.get 9 (N + k) * varVal N x y (N + k)) (N * N) =
      sumStrictPairs N (fun i j => fP i j * y i j) := by
    unfold sumStrictPairs
    have hgrid : ∀ (g : Nat → Int) (m : Nat),
        sumRange g (m * N) = sumRange (fun i => sumRange (fun j => g (i * N + j)) N) m := by
      intro g m
      induction m with
      | zero => rw [Nat.zero_mul]; rfl
      | succ k ih => rw [Nat.add_mul, Nat.one_mul, sumRange_split, ih, sumRange]
    rw [hgrid _ N]
    apply sumRange_congr; intro i hi
    apply sumRange_congr; intro j hj
    have heq : N + (i * N + j) = varPair N i j := by unfold varPair; omega
    rw [heq, hP i hi j hj]
    split
    · rename_i hij; rw [varVal_pair_lt hi hj hij]
    · simp
  rw [h1, h2]

/-- O(1)-PSD-cut verifier: checks ordinary rows in `Tree`, then adds the single PSD cut
`(wPsd, z0, z)` analytically at each singleton `i < N` and pair `i < j < N`! -/
def checkOrdWithPsd (N : Nat) (cert : List (RowKind × Int))
    (wPsd z0 : Int) (z : List Int) (cSingle cPair expectedTotalRhs : Int) : Bool :=
  let okRows := decide (0 ≤ wPsd) && cert.all fun (r, w) => decide (0 ≤ w) && rowValid N r
  let (t, ordRhs) := accumOrd N cert
  let okSing := (List.range N).all fun i =>
    let zi := z.getD i 0
    t.get 9 (varSingle i) + wPsd * (-(2 * z0 * zi) - zi * zi) == cSingle
  let okPair := (List.range N).all fun i =>
    (List.range N).all fun j =>
      if i < j then
        let zi := z.getD i 0
        let zj := z.getD j 0
        t.get 9 (varPair N i j) + wPsd * (-(2 * zi * zj)) == cPair
      else t.get 9 (varPair N i j) == 0
  okRows && okSing && okPair && (ordRhs + wPsd * (z0 * z0) == expectedTotalRhs)

/-- Master soundness theorem for `checkOrdWithPsd` (handles BOTH pure-linear certs with `wPsd = 0`
AND PSD-cut certs with `wPsd > 0`!). -/
theorem ord_psd_cert_sound {N : Nat} {scale : Int}
    {x : Nat → Int} {y : Nat → Nat → Int}
    (hN : N + N * N ≤ 512)
    (hF : FirstLiftFeasible N scale x y)
    (cert : List (RowKind × Int)) (wPsd z0 : Int) (z : List Int)
    (hP : 0 < wPsd → MomentPSD N scale x y)
    (cSingle cPair expectedRhs : Int)
    (hchk : checkOrdWithPsd N cert wPsd z0 z cSingle cPair expectedRhs = true) :
    cSingle * massS N x + cPair * sumStrictPairs N y ≤ expectedRhs * scale := by
  unfold checkOrdWithPsd at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hw_nn, hrowsB⟩, hsingB⟩, hpairB⟩, hrhs⟩ := hchk
  have hrows : ∀ p ∈ cert, 0 ≤ p.2 ∧ rowValid N p.1 = true := by
    intro p hp
    have := List.all_eq_true.mp hrowsB p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  let fS : Nat → Int := fun i => cSingle - wPsd * (-(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0)
  let fP : Nat → Nat → Int := fun i j => cPair - wPsd * (-(2 * z.getD i 0 * z.getD j 0))
  have hS : ∀ i < N, (accumOrd N cert).1.get 9 (varSingle i) = fS i := by
    intro i hi
    have heq := beq_iff_eq.mp (List.all_eq_true.mp hsingB i (List.mem_range.mpr hi))
    dsimp only [fS]; omega
  have hPair : ∀ i < N, ∀ j < N,
      (accumOrd N cert).1.get 9 (varPair N i j) = if i < j then fP i j else 0 := by
    intro i hi j hj
    have h1 := List.all_eq_true.mp hpairB i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, beq_iff_eq] at h2
      simp only [hij, ↓reduceIte, fP]; omega
    · simp only [hij, ↓reduceIte, beq_iff_eq] at h2
      simp only [hij, ↓reduceIte]; exact h2
  have hord := accumOrd_sound hN hF cert hrows
  dsimp only at hord
  rw [evalTree_grid_eq N _ x y fS fP hS hPair] at hord
  -- Decompose `fS` and `fP` into `(cSingle * S + cPair * sumStrictPairs) + wPsd * (quadForm - z0^2 * scale)`.
  have hpsd_nonneg : 0 ≤ wPsd * quadForm N scale x y z0 (fun i => z.getD i 0) := by
    by_cases hw0 : wPsd = 0
    · simp [hw0]
    · exact Int.mul_nonneg hw_nn (hP (by omega) z0 (fun i => z.getD i 0))
  have hsym : ∀ i < N, ∀ j < N,
      z.getD i 0 * z.getD j 0 * y i j = z.getD j 0 * z.getD i 0 * y j i := by
    intro i hi j hj
    rw [hF.symm i hi j hj, Int.mul_comm (z.getD i 0) (z.getD j 0)]
  have hq_exp : quadForm N scale x y z0 (fun i => z.getD i 0) =
      z0 * z0 * scale -
      sumRange (fun i => (-(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0) * x i) N -
      sumStrictPairs N (fun i j => (-(2 * z.getD i 0 * z.getD j 0)) * y i j) := by
    unfold quadForm
    rw [sumAllPairs_split_symm N (fun i j => z.getD i 0 * z.getD j 0 * y i j) hsym]
    have hsing : sumRange (fun i => (-(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0) * x i) N =
        -(2 * z0 * sumRange (fun i => z.getD i 0 * x i) N) -
        sumRange (fun i => z.getD i 0 * z.getD i 0 * y i i) N := by
      have hc : sumRange (fun i => (-(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0) * x i) N =
          sumRange (fun i => (-(2 * z0)) * (z.getD i 0 * x i) + (-1) * (z.getD i 0 * z.getD i 0 * y i i)) N := by
        apply sumRange_congr; intro i hi
        rw [hF.diag i hi, Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
        omega
      rw [hc, sumRange_add, sumRange_mul_left, sumRange_mul_left]
      rw [Int.neg_mul]; omega
    have hp : sumStrictPairs N (fun i j => (-(2 * z.getD i 0 * z.getD j 0)) * y i j) =
        -(2 * sumStrictPairs N (fun i j => z.getD i 0 * z.getD j 0 * y i j)) := by
      unfold sumStrictPairs
      have hc : sumRange (fun i => sumRange (fun j => if i < j then (-(2 * z.getD i 0 * z.getD j 0)) * y i j else 0) N) N =
          sumRange (fun i => (-2) * sumRange (fun j => if i < j then z.getD i 0 * z.getD j 0 * y i j else 0) N) N := by
        apply sumRange_congr; intro i _
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro j _
        split
        · have : -(2 * z.getD i 0 * z.getD j 0) = (-2) * (z.getD i 0 * z.getD j 0) := by
            rw [Int.neg_mul, Int.mul_assoc]
          rw [this, Int.mul_assoc]
        · simp
      rw [hc, sumRange_mul_left]; dsimp only; omega
    rw [hsing, hp]; dsimp only; omega
  have hsumS : sumRange (fun i => fS i * x i) N =
      cSingle * massS N x -
      wPsd * sumRange (fun i => (-(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0) * x i) N := by
    unfold massS
    rw [← sumRange_mul_left cSingle x N, ← sumRange_mul_left wPsd]
    have hc : sumRange (fun i => fS i * x i) N =
        sumRange (fun i => cSingle * x i + (-1) * (wPsd * ((-(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0) * x i))) N := by
      apply sumRange_congr; intro i _
      dsimp only [fS]; rw [Int.sub_mul, Int.mul_assoc]; omega
    rw [hc, sumRange_add, sumRange_mul_left (-1)]; omega
  have hsumP : sumStrictPairs N (fun i j => fP i j * y i j) =
      cPair * sumStrictPairs N y -
      wPsd * sumStrictPairs N (fun i j => (-(2 * z.getD i 0 * z.getD j 0)) * y i j) := by
    unfold sumStrictPairs
    rw [← sumRange_mul_left cPair, ← sumRange_mul_left wPsd]
    have hc : sumRange (fun i => sumRange (fun j => if i < j then fP i j * y i j else 0) N) N =
        sumRange (fun i => cPair * sumRange (fun j => if i < j then y i j else 0) N +
          (-1) * (wPsd * sumRange (fun j => if i < j then (-(2 * z.getD i 0 * z.getD j 0)) * y i j else 0) N)) N := by
      apply sumRange_congr; intro i _
      rw [← sumRange_mul_left cPair, ← sumRange_mul_left wPsd, ← sumRange_mul_left (-1), ← sumRange_add]
      apply sumRange_congr; intro j _
      split
      · dsimp only [fP]; rw [Int.sub_mul, Int.mul_assoc]; omega
      · simp
    rw [hc, sumRange_add, sumRange_mul_left (-1)]; dsimp only; omega
  rw [hsumS, hsumP] at hord
  rw [hq_exp, Int.mul_sub, Int.mul_sub] at hpsd_nonneg
  rw [← hrhs, Int.add_mul, Int.mul_assoc]
  omega

/-! ### 5. Fast Kernel-Checked Certificate Executions (`< 1s` total!) -/

set_option maxRecDepth 4096 in
private theorem check_sa1_n7 :
    checkOrdWithPsd 7 certSA1N7 0 0 [] 1 0 4 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd15_ordinary :
    checkOrdWithPsd 15 certPsdSeed15Ord 0 0 [] (-8883) 5076 86292 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd15_center :
    checkOrdWithPsd 15 certPsd15CenterOrd certPsd15CenterW certPsd15CenterZ0 certPsd15CenterZ
      5508 0 46764 = true := by decide

def negOnes (n : Nat) : List Int := List.replicate n (-1)

set_option maxRecDepth 4096 in
private theorem check_psd_seed15 :
    checkOrdWithPsd 15 certPsdSeed15Ord certPsdSeed15W certPsdSeed15T (negOnes 15)
      34263 0 291870 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd_seed16 :
    checkOrdWithPsd 16 certPsdSeed16Ord certPsdSeed16W certPsdSeed16T (negOnes 16)
      10710 0 96705 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd_seed17 :
    checkOrdWithPsd 17 certPsdSeed17Ord certPsdSeed17W certPsdSeed17T (negOnes 17)
      2224 0 21296 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd_seed18 :
    checkOrdWithPsd 18 certPsdSeed18Ord certPsdSeed18W certPsdSeed18T (negOnes 18)
      294 0 2960 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd_seed19 :
    checkOrdWithPsd 19 certPsdSeed19Ord certPsdSeed19W certPsdSeed19T (negOnes 19)
      1360450 0 14425216 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd_seed20 :
    checkOrdWithPsd 20 certPsdSeed20Ord certPsdSeed20W certPsdSeed20T (negOnes 20)
      16936 0 188560 = true := by decide

set_option maxRecDepth 4096 in
private theorem check_psd_seed21 :
    checkOrdWithPsd 21 certPsdSeed21Ord certPsdSeed21W certPsdSeed21T (negOnes 21)
      533520 0 6205248 = true := by decide

/-! ### 6. Main Theorems (`T5.10` Dual & Complete `T5.11`) -/

/-- **Theorem 5.10 (Matching Dual Upper Bound at `N = 7`):** `SA_{R1}(7) ≤ 4`. -/
theorem sa1_block7_upper {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 7 scale x y) :
    massS 7 x ≤ 4 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certSA1N7 0 0 [] (fun h => by omega) 1 0 4 check_sa1_n7
  omega

/-- **Theorem 5.10 (Subadditive Asymptotic Dual):** `SA_{R1}(7 m) ≤ 4 m` for all `m`. -/
theorem sa1_block7_multiples {m : Nat} {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible (7 * m) scale x y) :
    massS (7 * m) x ≤ 4 * (m : Int) * scale := by
  induction m generalizing x y with
  | zero => simp [massS, sumRange]
  | succ k ih =>
    have heq : 7 * (k + 1) = 7 * k + 7 := by omega
    rw [heq] at hF ⊢
    unfold massS
    rw [sumRange_split]
    have hL := ih (firstLift_restrict (off := 0) (m := 7 * k) (by omega) hF)
    have hR := sa1_block7_upper (firstLift_restrict (off := 7 * k) (m := 7) (by omega) hF)
    have hL' : sumRange x (7 * k) ≤ 4 * (k : Int) * scale := by simpa [massS] using hL
    have hR' : sumRange (fun i => x (7 * k + i)) 7 ≤ 4 * scale := by simpa [massS] using hR
    push_cast
    rw [Int.mul_add, Int.add_mul, Int.mul_one]
    omega

/-- **Theorem 5.11 (Ordinary First-Lift Inequality at `N = 15`):** `2 Q - 9 S ≤ 68 * scale`. -/
theorem psd_15_ordinary_quad {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 15 scale x y) :
    2 * massQ 15 y - 9 * massS 15 x ≤ 68 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed15Ord 0 0 [] (fun h => by omega)
    (-8883) 5076 86292 check_psd15_ordinary
  rw [massQ_eq_S_add_two_pairs hF]
  omega

/-- **Theorem 5.11 (Negative Direction Refutes Linear-Optimal Face at `N = 15`):**
On `7 S = 60 * scale`, `z = (60, -7, …, -7)` gives `zᵀ M z ≤ -44 * scale < 0`. -/
theorem psd_15_refutes_linear_face {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 15 scale x y) (hface : 7 * massS 15 x = 60 * scale) :
    quadForm 15 scale x y 60 (fun _ => -7) ≤ -44 * scale := by
  have hq := psd_15_ordinary_quad hF
  unfold quadForm
  have h1 : sumRange (fun i => (-7 : Int) * x i) 15 = (-7) * massS 15 x :=
    sumRange_mul_left (-7) x 15
  have h2 : sumAllPairs 15 (fun i j => (-7 : Int) * (-7) * y i j) = 49 * massQ 15 y := by
    unfold sumAllPairs massQ
    have h49 : ∀ i < 15, sumRange (fun j => (-7 : Int) * (-7) * y i j) 15 =
        49 * sumRange (fun j => y i j) 15 := fun i _ =>
      sumRange_mul_left 49 (fun j => y i j) 15
    rw [sumRange_congr h49, sumRange_mul_left]
    rfl
  rw [h1, h2]
  omega

/-- **Theorem 5.11 (Quadratic Onset Bound at `N = 15`):** `G(15) ≤ 17/2 < 60/7 = F(15)`. -/
theorem psd_15_le_17_over_2 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 15 scale x y) (hP : MomentPSD 15 scale x y) :
    2 * massS 15 x ≤ 17 * scale := by
  have hquad := psd_15_ordinary_quad hF
  have hschur := schur_complement_of_psd hF hP
  have hpos := hF.scale_pos
  have hSnn : 0 ≤ massS 15 x := sumRange_nonneg hF.x_nonneg
  have hmul : scale * (2 * massQ 15 y - 9 * massS 15 x) ≤ scale * (68 * scale) :=
    Int.mul_le_mul_of_nonneg_left hquad (by omega)
  have hpoly : (2 * massS 15 x - 17 * scale) * (massS 15 x + 4 * scale) ≤ 0 := by
    have hexp : (2 * massS 15 x - 17 * scale) * (massS 15 x + 4 * scale) =
        2 * (massS 15 x * massS 15 x) - 9 * (scale * massS 15 x) - 68 * (scale * scale) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have h1 : 2 * massS 15 x * massS 15 x = 2 * (massS 15 x * massS 15 x) := Int.mul_assoc ..
      have h2 : 2 * massS 15 x * (4 * scale) = 8 * (scale * massS 15 x) := by
        rw [Int.mul_comm (2 * massS 15 x) (4 * scale), Int.mul_assoc, Int.mul_left_comm scale 2,
            ← Int.mul_assoc]; omega
      have h3 : 17 * scale * massS 15 x = 17 * (scale * massS 15 x) := Int.mul_assoc ..
      have h4 : 17 * scale * (4 * scale) = 68 * (scale * scale) := by
        rw [Int.mul_assoc, Int.mul_left_comm scale 4 scale, ← Int.mul_assoc]; omega
      rw [h1, h2, h3, h4]; omega
    rw [hexp]
    rw [Int.mul_sub] at hmul
    have hmq : scale * (2 * massQ 15 y) = 2 * (scale * massQ 15 y) := Int.mul_left_comm ..
    have hms : scale * (9 * massS 15 x) = 9 * (scale * massS 15 x) := Int.mul_left_comm ..
    have hsc : scale * (68 * scale) = 68 * (scale * scale) := Int.mul_left_comm ..
    rw [hmq, hms, hsc] at hmul
    omega
  by_cases hle : 2 * massS 15 x ≤ 17 * scale
  · exact hle
  · exfalso
    have h1 : 0 < 2 * massS 15 x - 17 * scale := by omega
    have h2 : 0 < massS 15 x + 4 * scale := by omega
    have hprod := Int.mul_pos h1 h2
    omega

/-- **Theorem 5.11 (Center-Weighted PSD Cut at `N = 15`):** `51 * S ≤ 433 * scale` (`G(15) ≤ 433/51`). -/
theorem psd_15_center_cut_le_433_over_51 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 15 scale x y) (hP : MomentPSD 15 scale x y) :
    51 * massS 15 x ≤ 433 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsd15CenterOrd
    certPsd15CenterW certPsd15CenterZ0 certPsd15CenterZ (fun _ => hP) 5508 0 46764 check_psd15_center
  omega

theorem psd_strict_seed_15 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 15 scale x y) (hP : MomentPSD 15 scale x y) :
    7 * massS 15 x < 4 * 15 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed15Ord certPsdSeed15W certPsdSeed15T (negOnes 15)
    (fun _ => hP) 34263 0 291870 check_psd_seed15
  have hpos := hF.scale_pos; omega

theorem psd_strict_seed_16 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 16 scale x y) (hP : MomentPSD 16 scale x y) :
    7 * massS 16 x < 4 * 16 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed16Ord certPsdSeed16W certPsdSeed16T (negOnes 16)
    (fun _ => hP) 10710 0 96705 check_psd_seed16
  have hpos := hF.scale_pos; omega

theorem psd_strict_seed_17 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 17 scale x y) (hP : MomentPSD 17 scale x y) :
    7 * massS 17 x < 4 * 17 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed17Ord certPsdSeed17W certPsdSeed17T (negOnes 17)
    (fun _ => hP) 2224 0 21296 check_psd_seed17
  have hpos := hF.scale_pos; omega

theorem psd_strict_seed_18 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 18 scale x y) (hP : MomentPSD 18 scale x y) :
    7 * massS 18 x < 4 * 18 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed18Ord certPsdSeed18W certPsdSeed18T (negOnes 18)
    (fun _ => hP) 294 0 2960 check_psd_seed18
  have hpos := hF.scale_pos; omega

theorem psd_strict_seed_19 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 19 scale x y) (hP : MomentPSD 19 scale x y) :
    7 * massS 19 x < 4 * 19 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed19Ord certPsdSeed19W certPsdSeed19T (negOnes 19)
    (fun _ => hP) 1360450 0 14425216 check_psd_seed19
  have hpos := hF.scale_pos; omega

theorem psd_strict_seed_20 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 20 scale x y) (hP : MomentPSD 20 scale x y) :
    7 * massS 20 x < 4 * 20 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed20Ord certPsdSeed20W certPsdSeed20T (negOnes 20)
    (fun _ => hP) 16936 0 188560 check_psd_seed20
  have hpos := hF.scale_pos; omega

theorem psd_strict_seed_21 {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int}
    (hF : FirstLiftFeasible 21 scale x y) (hP : MomentPSD 21 scale x y) :
    7 * massS 21 x < 4 * 21 * scale := by
  have h := ord_psd_cert_sound (by decide) hF certPsdSeed21Ord certPsdSeed21W certPsdSeed21T (negOnes 21)
    (fun _ => hP) 533520 0 6205248 check_psd_seed21
  have hpos := hF.scale_pos; omega

/-- **Theorem 5.11 (Universal Strict PSD Separation for ALL `N ≥ 15`):**
Every feasible PSD point on `[0, N)` for ANY `N ≥ 15` satisfies `7 * S < 4 * N * scale`. -/
theorem psd_strict_gap_all_ge_15 :
    ∀ N : Nat, 15 ≤ N → ∀ {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int},
      FirstLiftFeasible N scale x y → MomentPSD N scale x y →
      7 * massS N x < 4 * (N : Int) * scale := by
  intro N
  suffices h : ∀ k N : Nat, N ≤ k → 15 ≤ N →
      ∀ {scale : Int} {x : Nat → Int} {y : Nat → Nat → Int},
        FirstLiftFeasible N scale x y → MomentPSD N scale x y →
        7 * massS N x < 4 * (N : Int) * scale from
    h N N (Nat.le_refl N)
  intro k
  induction k with
  | zero => intro N hle h15; omega
  | succ m ih =>
    intro N hle h15 scale x y hF hP
    by_cases h21 : N ≤ 21
    · have hcases : N = 15 ∨ N = 16 ∨ N = 17 ∨ N = 18 ∨ N = 19 ∨ N = 20 ∨ N = 21 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using psd_strict_seed_15 hF hP
      · simpa using psd_strict_seed_16 hF hP
      · simpa using psd_strict_seed_17 hF hP
      · simpa using psd_strict_seed_18 hF hP
      · simpa using psd_strict_seed_19 hF hP
      · simpa using psd_strict_seed_20 hF hP
      · simpa using psd_strict_seed_21 hF hP
    · have hN7 : N = (N - 7) + 7 := by omega
      rw [hN7] at hF hP ⊢
      unfold massS
      rw [sumRange_split]
      have hL := ih (N - 7) (by omega) (by omega)
        (firstLift_restrict (off := 0) (m := N - 7) (by omega) hF)
        (momentPSD_restrict (off := 0) (m := N - 7) (by omega) hP)
      have hR := sa1_block7_upper
        (firstLift_restrict (off := N - 7) (m := 7) (by omega) hF)
      have hL' : 7 * sumRange x (N - 7) < 4 * ((N - 7 : Nat) : Int) * scale := by
        simpa [massS] using hL
      have hR' : sumRange (fun i => x (N - 7 + i)) 7 ≤ 4 * scale := by
        simpa [massS] using hR
      have hcast : ((N - 7 + 7 : Nat) : Int) = ((N - 7 : Nat) : Int) + 7 := by omega
      rw [hcast, Int.mul_add, Int.mul_add, Int.add_mul]
      omega

/-! ### 7. Universal Modular PSD Lower Construction (`N ≤ 14` Equality & All `N ≥ 15`) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at this

private theorem cauchy_schwarz_int (q : Nat) (C : Nat → Int) :
    sumRange C q * sumRange C q ≤ (q : Int) * sumRange (fun r => C r * C r) q := by
  have hnn : 0 ≤ sumAllPairs q (fun r s => (C r - C s) * (C r - C s)) := by
    unfold sumAllPairs
    apply sumRange_nonneg; intro r _
    apply sumRange_nonneg; intro s _
    exact int_sq_nonneg (C r - C s)
  have hexp : sumAllPairs q (fun r s => (C r - C s) * (C r - C s)) =
      2 * ((q : Int) * sumRange (fun r => C r * C r) q - sumRange C q * sumRange C q) := by
    unfold sumAllPairs
    have hinner : ∀ r < q, sumRange (fun s => (C r - C s) * (C r - C s)) q =
        (q : Int) * (C r * C r) + sumRange (fun s => C s * C s) q - 2 * C r * sumRange C q := by
      intro r _
      have hrew : sumRange (fun s => (C r - C s) * (C r - C s)) q =
          sumRange (fun s => (C r * C r + C s * C s) + (-(2 * C r)) * C s) q := by
        apply sumRange_congr; intro s _
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul]
        have hcomm : C s * C r = C r * C s := Int.mul_comm ..
        have h2 : 2 * C r * C s = C r * C s + C r * C s := by rw [Int.mul_assoc]; omega
        rw [hcomm, h2]; omega
      rw [hrew, sumRange_add, sumRange_add, sumRange_const, sumRange_mul_left, Int.neg_mul]
      omega
    rw [sumRange_congr hinner]
    have hsplit : sumRange (fun r => (q : Int) * (C r * C r) + sumRange (fun s => C s * C s) q - 2 * C r * sumRange C q) q =
        sumRange (fun r => ((q : Int) * (C r * C r) + sumRange (fun s => C s * C s) q) + (-2 * sumRange C q) * C r) q := by
      apply sumRange_congr; intro r _
      have : (-2 * sumRange C q) * C r = -(2 * C r * sumRange C q) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc 2, Int.mul_comm (sumRange C q) (C r), ← Int.mul_assoc 2]
      rw [this]; omega
    rw [hsplit, sumRange_add, sumRange_add, sumRange_mul_left, sumRange_const, sumRange_mul_left]
    have hmul : (-2 * sumRange C q) * sumRange C q = -(2 * (sumRange C q * sumRange C q)) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
    rw [hmul, Int.mul_sub]; omega
  rw [hexp] at hnn; omega

def modX (q : Nat) (_ : Nat) : Int := 2 * ((q : Int) + 1)
def modY (q : Nat) (i j : Nat) : Int :=
  if i % q = j % q then 2 * ((q : Int) + 1) else (q : Int) + 1

private theorem add_mod_ne_self {q a b : Nat} (hb1 : 1 ≤ b) (hbq : b < q) :
    a % q ≠ (a + b) % q := by
  intro heq
  have hmod : (a + b) % q = (a % q + b % q) % q := Nat.add_mod a b q
  rw [Nat.mod_eq_of_lt hbq] at hmod
  have hlt : a % q < q := Nat.mod_lt a (by omega)
  by_cases hsum : a % q + b < q
  · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
  · have hsub : a % q + b - q < q := by omega
    have hq_mod : (a % q + b) % q = (a % q + b - q) % q := Nat.mod_eq_sub_mod (by omega)
    rw [hq_mod, Nat.mod_eq_of_lt hsub] at hmod; omega

private theorem mod_triple_distinct {q a d : Nat} (hq : 1 ≤ q) (hodd : q % 2 = 1)
    (hd1 : 1 ≤ d) (hdq : d < q) :
    a % q ≠ (a + d) % q ∧ (a + d) % q ≠ (a + 2 * d) % q ∧ a % q ≠ (a + 2 * d) % q := by
  have hne1 : a % q ≠ (a + d) % q := add_mod_ne_self hd1 hdq
  have hne2 : (a + d) % q ≠ (a + 2 * d) % q := by
    have hstep : a + 2 * d = (a + d) + d := by omega
    rw [hstep]
    exact add_mod_ne_self hd1 hdq
  have hne3 : a % q ≠ (a + 2 * d) % q := by
    have h2d_pos : 1 ≤ (2 * d) % q := by
      by_cases h2lt : 2 * d < q
      · rw [Nat.mod_eq_of_lt h2lt]; omega
      · have h2sub : 2 * d - q < q := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2sub]; omega
    have h2d_lt : (2 * d) % q < q := Nat.mod_lt (2 * d) (by omega)
    have hrew : (a + 2 * d) % q = (a + (2 * d) % q) % q := by
      rw [Nat.add_mod, Nat.add_mod a ((2 * d) % q), Nat.mod_mod]
    rw [hrew]
    exact add_mod_ne_self h2d_pos h2d_lt
  exact ⟨hne1, hne2, hne3⟩

/-- **Theorem 5.11 (Universal Modular Feasible Point):** First-lift feasible for every `N ≤ 2 q`
and odd `q ≥ 7`. -/
theorem psd_modular_feasible {N q : Nat} (hq7 : 7 ≤ q) (hodd : q % 2 = 1) (hNq : N ≤ 2 * q) :
    FirstLiftFeasible N (4 * (q : Int)) (modX q) (modY q) where
  scale_pos := by omega
  symm := fun i _ j _ => by
    unfold modY
    by_cases h : i % q = j % q
    · simp [h]
    · simp [h, Ne.symm h]
  diag := fun i _ => by simp [modX, modY]
  x_nonneg := fun _ _ => by unfold modX; omega
  x_le := fun _ _ => by unfold modX; omega
  y_nonneg := fun i _ j _ => by unfold modY; split <;> omega
  y_le := fun i _ j _ => by unfold modY; split <;> omega
  pair_le_left := fun i _ j _ => by unfold modX modY; split <;> omega
  pair_le_right := fun i _ j _ => by unfold modX modY; split <;> omega
  pair_lower := fun i _ j _ => by unfold modX modY; split <;> omega
  ap_base := fun _ _ _ _ => by unfold modX; omega
  ap_times := fun a d j hd hlt _ => by
    have hdq : d < q := by omega
    obtain ⟨h1, h2, h3⟩ := mod_triple_distinct (by omega) hodd hd hdq
    unfold modX modY
    by_cases c1 : a % q = j % q
    · have c2 : (a + d) % q ≠ j % q := fun h => h1 (c1.trans h.symm)
      have c3 : (a + 2 * d) % q ≠ j % q := fun h => h3 (c1.trans h.symm)
      simp [c1, c2, c3]; omega
    · by_cases c2 : (a + d) % q = j % q
      · have c3 : (a + 2 * d) % q ≠ j % q := fun h => h2 (c2.trans h.symm)
        simp [c1, c2, c3]; omega
      · by_cases c3 : (a + 2 * d) % q = j % q
        · simp [c1, c2, c3]; omega
        · simp [c1, c2, c3]; omega
  ap_compl := fun a d j hd hlt _ => by
    have hdq : d < q := by omega
    obtain ⟨h1, h2, h3⟩ := mod_triple_distinct (by omega) hodd hd hdq
    unfold modX modY
    by_cases c1 : a % q = j % q
    · have c2 : (a + d) % q ≠ j % q := fun h => h1 (c1.trans h.symm)
      have c3 : (a + 2 * d) % q ≠ j % q := fun h => h3 (c1.trans h.symm)
      simp [c1, c2, c3]; omega
    · by_cases c2 : (a + d) % q = j % q
      · have c3 : (a + 2 * d) % q ≠ j % q := fun h => h2 (c2.trans h.symm)
        simp [c1, c2, c3]; omega
      · by_cases c3 : (a + 2 * d) % q = j % q
        · simp [c1, c2, c3]; omega
        · simp [c1, c2, c3]; omega

/-- **Theorem 5.11 (Universal Modular PSD Proof):** `q · zᵀ M z ≥ (2 q z₀ + (q + 1) T)² ≥ 0`. -/
theorem psd_modular_psd (N q : Nat) (hq : 1 ≤ q) :
    MomentPSD N (4 * (q : Int)) (modX q) (modY q) := by
  intro z0 z
  let C : Nat → Int := fun r => sumRange (fun i => if i % q = r then z i else 0) N
  let T : Int := sumRange z N
  have hsumC : sumRange C q = T := by
    unfold C T
    rw [sumRange_swap (fun r i => if i % q = r then z i else 0) q N]
    apply sumRange_congr; intro i _
    have hlt : i % q < q := Nat.mod_lt i (by omega)
    rw [sumRange_congr (g := fun r => if r = i % q then z i else 0) (fun r _ => by
      by_cases h : i % q = r
      · simp [h]
      · simp [h, Ne.symm h])]
    exact sumRange_spike (i % q) (z i) q hlt
  have hquad_same :
      sumAllPairs N (fun i j => if i % q = j % q then z i * z j else 0) =
      sumRange (fun r => C r * C r) q := by
    have hCsq : ∀ r : Nat, C r * C r =
        sumAllPairs N (fun i j => if i % q = r ∧ j % q = r then z i * z j else 0) := by
      intro r
      unfold C sumAllPairs
      have h1 : ∀ i < N, sumRange (fun j => if i % q = r ∧ j % q = r then z i * z j else 0) N =
          (if i % q = r then z i else 0) * sumRange (fun j => if j % q = r then z j else 0) N := by
        intro i _
        by_cases hir : i % q = r
        · simp only [hir, true_and, ↓reduceIte]
          rw [← sumRange_mul_left]
          apply sumRange_congr; intro j _; split <;> simp
        · simp only [hir, false_and, ↓reduceIte, Int.zero_mul]
          exact sumRange_zero N
      rw [sumRange_congr h1]
      exact (sumRange_mul_right _ _ N).symm
    rw [sumRange_congr (fun r _ => hCsq r)]
    unfold sumAllPairs
    have hswap3 : ∀ m : Nat,
        sumRange (fun r => sumRange (fun i => sumRange (fun j => if i % q = r ∧ j % q = r then z i * z j else 0) N) N) m =
        sumRange (fun i => sumRange (fun j => sumRange (fun r => if i % q = r ∧ j % q = r then z i * z j else 0) m) N) N := by
      intro m
      induction m with
      | zero =>
        simp only [sumRange]
        have hz : sumRange (fun _ => sumRange (fun _ => (0 : Int)) N) N = 0 := by
          rw [sumRange_congr (g := fun _ => 0) (fun _ _ => sumRange_zero N), sumRange_zero]
        exact hz.symm
      | succ m ih =>
        simp only [sumRange, ih]
        rw [← sumRange_add]
        apply sumRange_congr; intro i _
        rw [← sumRange_add]
    rw [hswap3 q]
    apply sumRange_congr; intro i _
    apply sumRange_congr; intro j _
    by_cases hij : i % q = j % q
    · simp only [hij, ↓reduceIte]
      have hlt : j % q < q := Nat.mod_lt j (by omega)
      rw [sumRange_congr (g := fun r => if r = j % q then z i * z j else 0) (fun r _ => by
        by_cases hr : r = j % q
        · simp [hr]
        · simp [hr, Ne.symm hr])]
      exact (sumRange_spike (j % q) (z i * z j) q hlt).symm
    · simp only [hij, ↓reduceIte]
      rw [sumRange_congr (g := fun _ => 0) (fun r _ => by
        have hf : ¬ (i % q = r ∧ j % q = r) := fun h => hij (h.1.trans h.2.symm)
        simp [hf]), sumRange_zero]
  have hTsq : sumAllPairs N (fun i j => z i * z j) = T * T := by
    unfold sumAllPairs T
    rw [sumRange_congr (fun i _ => sumRange_mul_left (z i) z N)]
    exact sumRange_mul_right z (sumRange z N) N
  let qi : Int := (q : Int)
  let Qsum : Int := sumRange (fun r => C r * C r) q
  have hquad_mod : quadForm N (4 * qi) (modX q) (modY q) z0 z =
      4 * qi * (z0 * z0) + 4 * (qi + 1) * z0 * T + (qi + 1) * (T * T + Qsum) := by
    unfold quadForm
    have hlin : sumRange (fun i => z i * modX q i) N = 2 * (qi + 1) * T := by
      unfold modX T
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro i _; exact Int.mul_comm ..
    have hpair : sumAllPairs N (fun i j => z i * z j * modY q i j) =
        (qi + 1) * (T * T + Qsum) := by
      dsimp only [Qsum]
      rw [← hTsq, ← hquad_same, Int.mul_add]
      unfold sumAllPairs
      rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
      apply sumRange_congr; intro i _
      rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
      apply sumRange_congr; intro j _
      unfold modY
      by_cases hij : i % q = j % q
      · simp only [hij, ↓reduceIte]
        have h2 : z i * z j * (2 * (qi + 1)) = (qi + 1) * (z i * z j) + (qi + 1) * (z i * z j) := by
          rw [Int.mul_comm (z i * z j), Int.mul_assoc]; omega
        exact h2
      · simp only [hij, ↓reduceIte, Int.mul_zero, Int.add_zero]
        exact Int.mul_comm ..
    rw [hlin, hpair]
    have h1 : z0 * z0 * (4 * qi) = 4 * qi * (z0 * z0) := Int.mul_comm ..
    have h2 : 2 * z0 * (2 * (qi + 1) * T) = 4 * (qi + 1) * z0 * T := by
      have ha : 2 * z0 * (2 * (qi + 1) * T) = 2 * (2 * ((qi + 1) * (z0 * T))) := by
        rw [Int.mul_assoc 2 z0, Int.mul_assoc 2 (qi + 1), Int.mul_left_comm z0 2,
            Int.mul_left_comm z0 (qi + 1)]
      have hb : 4 * (qi + 1) * z0 * T = 2 * (2 * ((qi + 1) * (z0 * T))) := by
        rw [Int.mul_assoc 4 (qi + 1), Int.mul_assoc 4 ((qi + 1) * z0),
            Int.mul_assoc (qi + 1) z0 T]
        omega
      rw [ha, hb]
    rw [h1, h2]
  change 0 ≤ quadForm N (4 * qi) (modX q) (modY q) z0 z
  rw [hquad_mod]
  have hcs : T * T ≤ qi * Qsum := by
    have := cauchy_schwarz_int q C
    rwa [hsumC] at this
  have hsq_nn : 0 ≤ (2 * qi * z0 + (qi + 1) * T) * (2 * qi * z0 + (qi + 1) * T) :=
    int_sq_nonneg _
  have hdiff : qi * (4 * qi * (z0 * z0) + 4 * (qi + 1) * z0 * T + (qi + 1) * (T * T + Qsum)) -
      (2 * qi * z0 + (qi + 1) * T) * (2 * qi * z0 + (qi + 1) * T) =
      (qi + 1) * (qi * Qsum - T * T) := by
    have hL : qi * (4 * qi * (z0 * z0) + 4 * (qi + 1) * z0 * T + (qi + 1) * (T * T + Qsum)) =
        qi * (4 * qi * (z0 * z0)) + qi * (4 * (qi + 1) * z0 * T) + qi * ((qi + 1) * (T * T + Qsum)) := by
      rw [Int.mul_add, Int.mul_add]
    have hR : (2 * qi * z0 + (qi + 1) * T) * (2 * qi * z0 + (qi + 1) * T) =
        2 * qi * z0 * (2 * qi * z0) + (2 * qi * z0 * ((qi + 1) * T) + (qi + 1) * T * (2 * qi * z0)) +
        (qi + 1) * T * ((qi + 1) * T) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e1 : qi * (4 * qi * (z0 * z0)) = 2 * qi * z0 * (2 * qi * z0) := by
      have l : qi * (4 * qi * (z0 * z0)) = 4 * (qi * qi) * (z0 * z0) := by
        rw [← Int.mul_assoc, Int.mul_left_comm qi 4 qi, Int.mul_assoc 4]
      have r : 2 * qi * z0 * (2 * qi * z0) = 4 * (qi * qi) * (z0 * z0) := by
        rw [Int.mul_assoc (2 * qi) z0, Int.mul_left_comm z0 (2 * qi), ← Int.mul_assoc,
            Int.mul_assoc 2 qi, Int.mul_left_comm qi 2, ← Int.mul_assoc, ← Int.mul_assoc,
            Int.mul_assoc (2 * 2 * (qi * qi)) z0 z0]
        have h22 : (2 : Int) * 2 = 4 := rfl
        rw [h22]
      rw [l, r]
    have e2 : qi * (4 * (qi + 1) * z0 * T) =
        2 * qi * z0 * ((qi + 1) * T) + (qi + 1) * T * (2 * qi * z0) := by
      have c1 : 2 * qi * z0 * ((qi + 1) * T) = 2 * (qi * ((qi + 1) * (z0 * T))) := by
        rw [Int.mul_assoc 2 qi, Int.mul_assoc 2, Int.mul_assoc qi z0,
            Int.mul_left_comm z0 (qi + 1)]
      have c2 : (qi + 1) * T * (2 * qi * z0) = 2 * (qi * ((qi + 1) * (z0 * T))) := by
        rw [Int.mul_comm ((qi + 1) * T) (2 * qi * z0)]; exact c1
      have c3 : qi * (4 * (qi + 1) * z0 * T) = 4 * (qi * ((qi + 1) * (z0 * T))) := by
        rw [Int.mul_assoc 4 (qi + 1), Int.mul_assoc 4 ((qi + 1) * z0),
            Int.mul_assoc (qi + 1) z0 T, Int.mul_left_comm qi 4]
      rw [c1, c2, c3]; omega
    have e3 : qi * ((qi + 1) * (T * T + Qsum)) - (qi + 1) * T * ((qi + 1) * T) =
        (qi + 1) * (qi * Qsum - T * T) := by
      have d1 : qi * ((qi + 1) * (T * T + Qsum)) =
          (qi + 1) * (qi * (T * T)) + (qi + 1) * (qi * Qsum) := by
        rw [Int.mul_left_comm, Int.mul_add, Int.mul_add]
      have d2 : (qi + 1) * T * ((qi + 1) * T) =
          (qi + 1) * (qi * (T * T)) + (qi + 1) * (T * T) := by
        have h : (qi + 1) * T * ((qi + 1) * T) = (qi + 1) * ((qi + 1) * (T * T)) := by
          rw [Int.mul_assoc (qi + 1) T, Int.mul_left_comm T (qi + 1), ← Int.mul_assoc]
        have hinner : (qi + 1) * (T * T) = qi * (T * T) + T * T := by
          rw [Int.add_mul, Int.one_mul]
        rw [h]
        conv => lhs; arg 2; rw [hinner]
        rw [Int.mul_add]
      rw [d1, d2, Int.mul_sub]; omega
    rw [hL, hR, e1, e2]
    omega
  have hprod_nn : 0 ≤ (qi + 1) * (qi * Qsum - T * T) :=
    Int.mul_nonneg (by omega) (by omega)
  have hq_pos : 0 < qi := by omega
  by_cases hval : 0 ≤ 4 * qi * (z0 * z0) + 4 * (qi + 1) * z0 * T + (qi + 1) * (T * T + Qsum)
  · exact hval
  · exfalso
    have hlt : 4 * qi * (z0 * z0) + 4 * (qi + 1) * z0 * T + (qi + 1) * (T * T + Qsum) < 0 := by omega
    have hneg := Int.mul_lt_mul_of_pos_left hlt hq_pos
    simp at hneg
    omega

theorem psd_modular_mass (N q : Nat) :
    massS N (modX q) = (N : Int) * (2 * ((q : Int) + 1)) := by
  unfold massS modX
  exact sumRange_const _ N

/-- Corollary (`q = 7`, `N ≤ 14`): attains `4 N / 7` as a feasible PSD point. -/
theorem psd_mod7_attains_4_over_7 {N : Nat} (hN : N ≤ 14) :
    FirstLiftFeasible N 28 (modX 7) (modY 7) ∧
    MomentPSD N 28 (modX 7) (modY 7) ∧
    7 * massS N (modX 7) = 4 * (N : Int) * 28 := by
  refine ⟨psd_modular_feasible (N := N) (q := 7) (by decide) (by decide) (by omega),
          psd_modular_psd N 7 (by decide), ?_⟩
  rw [psd_modular_mass]; omega

/-- Corollary (`N = 15, q = 9`): attains `25/3` as a feasible PSD point
(matching `25/3 ≤ G(15) ≤ 433/51`). -/
theorem psd_15_lower_25_over_3 :
    FirstLiftFeasible 15 36 (modX 9) (modY 9) ∧
    MomentPSD 15 36 (modX 9) (modY 9) ∧
    3 * massS 15 (modX 9) = 25 * 36 := by
  refine ⟨psd_modular_feasible (N := 15) (q := 9) (by decide) (by decide) (by decide),
          psd_modular_psd 15 9 (by decide), ?_⟩
  rw [psd_modular_mass]; decide

end Neon4Erdos142
