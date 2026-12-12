import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology

noncomputable section
namespace Defect142
def defectOp (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  12*f n - 3*f (n^4) - 2*f (n^9)

def step (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f (n^4)/4 + f (n^9)/6

def orbit (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | j+1 => step (orbit f j)

private lemma up4 (n : ℕ) : n ≤ n^4 := Nat.le_self_pow (by decide) n
private lemma up9 (n : ℕ) : n ≤ n^9 := Nat.le_self_pow (by decide) n

private lemma step_bound {u v : ℕ → ℝ} {n : ℕ} {b : ℝ}
    (a : |u (n^4)-v (n^4)| ≤ b) (c : |u (n^9)-v (n^9)| ≤ b) :
    |step u n - step v n| ≤ 5/12*b := by
  unfold step
  rw [abs_le] at *
  constructor <;> linarith

theorem orbit_error {f : ℕ → ℝ} {N : ℕ} {e : ℝ}
    (h : ∀ n, N ≤ n → |defectOp f n| ≤ e)
    (j n : ℕ) (hn : N ≤ n) : |orbit f j n - f n| ≤ e/7 := by
  induction j generalizing n with
  | zero =>
    have : 0 ≤ e := le_trans (abs_nonneg _) (h n hn)
    simp only [orbit, sub_self, abs_zero]; linarith
  | succ j ih =>
    have b := step_bound (ih _ (le_trans hn (up4 n))) (ih _ (le_trans hn (up9 n)))
    have h' := abs_le.mp (h n hn)
    unfold defectOp at h'
    have bb := abs_le.mp b
    rw [orbit]
    unfold step at bb ⊢
    apply abs_le.mpr
    constructor <;> linarith

private lemma orbit_diff {f : ℕ → ℝ} {e : ℝ}
    (h : ∀ n, |defectOp f n| ≤ e)
    (j i n : ℕ) : |orbit f (i+j) n - orbit f j n| ≤ (5/12)^j * (e/7) := by
  induction j generalizing n with
  | zero => simpa [orbit] using orbit_error (N:=0) (fun n _ => h n) i n (by omega)
  | succ j ih =>
    rw [Nat.add_succ, orbit, orbit, pow_succ]
    have b := step_bound (ih (n^4)) (ih (n^9))
    exact b.trans (by apply le_of_eq; ring)

private theorem geometric_zero (b : ℝ) :
    Tendsto (fun j : ℕ => (5/12:ℝ)^j * b) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 5/12 by norm_num) (by norm_num)).mul_const b

theorem envelope (f : ℕ → ℝ)
    (hm : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (hd : Tendsto (defectOp f) atTop (𝓝 0)) :
    ∃ v : ℕ → ℝ, Monotone v ∧ (∀ n, v n = step v n) ∧
      ∀ (e : ℝ) (N : ℕ), (∀ n, N ≤ n → |defectOp f n| ≤ e) →
        ∀ n, N ≤ n → |v n - f n| ≤ e/7 := by
  obtain ⟨e,he⟩ := hd.abs.bddAbove_range
  have bound : ∀ n, |defectOp f n| ≤ e := fun n => he ⟨n,rfl⟩
  have conv (n : ℕ) : ∃ l, Tendsto (fun j => orbit f j n) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_geometric (5/12) (e/7) (by norm_num)
    intro j
    rw [dist_comm, Real.dist_eq, mul_comm]
    simpa only [Nat.add_comm 1 j] using orbit_diff bound j 1 n
  choose v hv using conv
  have fix (n : ℕ) : v n = step v n := by
    have h := (hv n).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h (((hv (n^4)).div_const 4).add ((hv (n^9)).div_const 6))
  have mono2 (m n : ℕ) (h2 : 2 ≤ m) (h : m ≤ n) : v m ≤ v n := by
    obtain ⟨b,hb⟩ := hm
    have aux (j a c : ℕ) (ha : 2 ≤ a) (hac : a ≤ c) :
        orbit f j a - orbit f j c ≤ (5/12)^j * b := by
      induction j generalizing a c with
      | zero => simp only [orbit, pow_zero, one_mul]; linarith [hb a c ha hac]
      | succ j ih =>
        have p := ih (a^4) (c^4) (le_trans ha (up4 _)) (Nat.pow_le_pow_left hac _)
        have q := ih (a^9) (c^9) (le_trans ha (up9 _)) (Nat.pow_le_pow_left hac _)
        simp only [orbit, step, pow_succ (5/12 : ℝ) j]
        linarith
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto' ((hv m).sub (hv n))
      (geometric_zero b) (fun j => aux j m n h2 h))
  have nn (n : ℕ) (hn : 2 ≤ n) : 0 ≤ v n := by
    have h := fix n
    unfold step at h
    linarith [mono2 n (n^4) hn (up4 n), mono2 n (n^9) hn (up9 n)]
  have small (m : ℕ) (hm' : m < 2) : v m = 0 := by
    have h := fix m
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> norm_num [step] at h <;> linarith
  refine ⟨v,?_,fix,?_⟩
  · intro m n h
    by_cases h2 : 2 ≤ m
    · exact mono2 m n h2 h
    rw [small m (by omega)]
    by_cases hn : 2 ≤ n
    · exact nn n hn
    · rw [small n (by omega)]
  · intro t N ht n hn
    exact le_of_tendsto (((hv n).sub_const (f n)).abs)
      (Eventually.of_forall fun j => orbit_error ht j n hn)

#print axioms envelope
end Defect142
