import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology

noncomputable section
namespace Order142

private def Q (f : ℕ → ℝ) (p n : ℕ) := f (n^p) / f n
private def T (p n j : ℕ) := n^(p^j)

private lemma T_step (p n j : ℕ) : T p n (j+1) = (T p n j)^p := by
  unfold T
  rw [pow_succ, pow_mul]

private lemma T_shift (p n j : ℕ) : T p n (j+1) = T p (n^p) j := by
  unfold T
  rw [pow_succ', pow_mul]

private lemma T_ge {p : ℕ} (hp : 2 ≤ p) (n j : ℕ) : n ≤ T p n j :=
  Nat.le_self_pow (pow_ne_zero _ (by omega : p ≠ 0)) _

private structure Tail (f : ℕ → ℝ) (p N : ℕ) (b c C : ℝ) : Prop where
  hp : 2 ≤ p
  hN : 2 ≤ N
  hc : 1 < c
  hC : 0 < C
  low : ∀ n, N ≤ n → 1 ≤ f n ∧ b ≤ f n
  grow : ∀ n, N ≤ n → c * f n ≤ f (n^p)
  error : ∀ n, N ≤ n → |f (n^(p^2)) - (f (n^p))^2 / f n| ≤ (c-1) * C
  compare : ∀ m n, 2 ≤ m → m ≤ n → f m ≤ f n + b

variable {f : ℕ → ℝ} {p N : ℕ} {b c C : ℝ}

private lemma Tail.pos (h : Tail f p N b c C) {n : ℕ} (hn : N ≤ n) :
    0 < f n := lt_of_lt_of_le zero_lt_one (h.low n hn).1

private lemma Tail.tube (h : Tail f p N b c C) (j n : ℕ) (hn : N ≤ n) :
    |Q f p (T p n j) - Q f p n| * f n ≤ C := by
  induction j generalizing n with
  | zero => simp [T, h.hC.le]
  | succ j ih =>
    have np : N ≤ n^p := hn.trans (Nat.le_self_pow (by have := h.hp; omega) n)
    have e : |Q f p (n^p) - Q f p n| * f (n^p) ≤ (c-1)*C := by
      rw [← abs_of_pos (h.pos np)]
      rw [← abs_mul, sub_mul]
      unfold Q
      rw [div_mul_cancel₀ _ (h.pos np).ne', div_mul_eq_mul_div, ← sq,
        ← pow_mul, ← sq]
      exact h.error n hn
    rw [T_shift]
    have bound : |Q f p (T p (n^p) j) - Q f p n| * f (n^p) ≤ c*C := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (abs_sub_le _ (Q f p (n^p)) _) (h.pos np).le) ?_
      rw [add_mul]
      linarith only [ih _ np, e]
    apply le_of_mul_le_mul_left _ (lt_trans zero_lt_one h.hc)
    linarith only [bound, mul_le_mul_of_nonneg_left (h.grow n hn)
      (abs_nonneg (Q f p (T p (n^p) j) - Q f p n))]

private lemma growth_compare (x y : ℕ → ℝ) (A B : ℝ) (hB : 0 < B)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j)
    (hxy : ∀ j, x j ≤ 2 * y j)
    (hA : ∀ j, A * x j ≤ x (j+1)) (hB' : ∀ j, y (j+1) ≤ B * y j) :
    A ≤ B := by
  by_contra! hab
  have gt : 1 < A / B := (one_lt_div hB).mpr hab
  have hA0 : 0 < A := hB.trans hab
  have ind (j : ℕ) : (A/B)^j * x 0 * y j ≤ y 0 * x j := by
    induction j with
    | zero => simp [mul_comm]
    | succ j ih =>
      calc
        (A/B)^(j+1) * x 0 * y (j+1) ≤ (A/B)^(j+1) * x 0 * (B * y j) :=
          mul_le_mul_of_nonneg_left (hB' j) (by have := hx 0; positivity)
        _ = A * ((A/B)^j * x 0 * y j) := by rw [pow_succ]; field_simp
        _ ≤ A * (y 0 * x j) := mul_le_mul_of_nonneg_left ih hA0.le
        _ = y 0 * (A * x j) := by ring
        _ ≤ y 0 * x (j+1) := mul_le_mul_of_nonneg_left (hA j) (hy 0).le
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2 * y 0 / x 0) gt
  have lt := mul_lt_mul_of_pos_right ((div_lt_iff₀ (hx 0)).mp hj) (hy j)
  linarith only [lt, ind j, mul_le_mul_of_nonneg_left (hxy j) (hy 0).le]

private lemma Tail.q_low (h : Tail f p N b c C) {n : ℕ} (hn : N ≤ n) : c ≤ Q f p n :=
  (le_div_iff₀ (h.pos hn)).mpr (h.grow n hn)

private lemma Tail.compare_tubes (h : Tail f p N b c C) (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    Q f p n - C / f n ≤ Q f p m + C / f m := by
  have two := h.hN
  let X := fun j => T p n j
  let Y := fun j => T p m (n+j)
  have xge (j : ℕ) : N ≤ X j := hn.trans (T_ge h.hp n j)
  have yge (j : ℕ) : N ≤ Y j := hm.trans (T_ge h.hp m (n+j))
  have xyle (j : ℕ) : X j ≤ Y j := by
    have ln : n ≤ m^(p^n) := by
      have l : n ≤ 2^n := Nat.lt_two_pow_self.le
      exact l.trans ((Nat.pow_le_pow_left (two.trans hm) _).trans
        (Nat.pow_le_pow_right (by omega) (l.trans (Nat.pow_le_pow_left h.hp _))))
    unfold X Y T
    rw [pow_add, pow_mul]
    exact Nat.pow_le_pow_left ln _
  have leq (j : ℕ) : f (X j) ≤ 2 * f (Y j) := by
    linarith only [h.compare _ _ (two.trans (xge j)) (xyle j), (h.low _ (yge j)).2]
  apply growth_compare (fun j => f (X j)) (fun j => f (Y j)) _ _ _ (fun j => h.pos (xge j))
    (fun j => h.pos (yge j)) leq
  · intro j
    have l := (abs_le.mp ((le_div_iff₀ (h.pos hn)).mpr (h.tube j n hn))).1
    have ratio : Q f p n - C / f n ≤ Q f p (X j) := by unfold X; linarith
    change _ ≤ f (T p n (j+1))
    rw [T_step]
    exact (le_div_iff₀ (h.pos (xge j))).mp ratio
  · intro j
    have l := (abs_le.mp ((le_div_iff₀ (h.pos hm)).mpr (h.tube (n+j) m hm))).2
    have ratio : Q f p (Y j) ≤ Q f p m + C / f m := by unfold Y; linarith
    change f (T p m (n+(j+1))) ≤ _
    rw [← Nat.add_assoc, T_step]
    exact (div_le_iff₀ (h.pos (yge j))).mp ratio
  · exact add_pos (zero_lt_one.trans (h.hc.trans_le (h.q_low hm))) (div_pos h.hC (h.pos hm))

private lemma Tail.together (h : Tail f p N b c C) (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    |Q f p n - Q f p m| ≤ C / f n + C / f m := by
  apply abs_le.mpr
  constructor <;> linarith only [h.compare_tubes n m hn hm, h.compare_tubes m n hm hn]

/-- A vanishing second-order power residual forces a single asymptotic
multiplier on the whole tail, with additive error tending to zero. -/
theorem ratio_stability (f : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) (hf : Tendsto f atTop atTop)
    (ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (hg : ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop, c * f n ≤ f (n^p))
    (he : Tendsto (fun n => f (n^(p^2)) - (f (n^p))^2 / f n) atTop (𝓝 0)) :
    ∃ A : ℝ, 1 < A ∧ Tendsto (fun n => f (n^p) - A * f n) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,hc,hg⟩ := hg
  have tails (e : ℝ) (ep : 0 < e) : ∃ N : ℕ, Tail f p N b c e := by
    have ed := he.eventually (Metric.ball_mem_nhds 0 (mul_pos (sub_pos.mpr hc) ep))
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
      (((hf.eventually (eventually_ge_atTop 1)).and
        (hf.eventually (eventually_ge_atTop b))).and (hg.and ed)))
    refine ⟨N,hp,(hN N le_rfl).1,hc,ep,fun n hn => (hN n hn).2.1,
      fun n hn => (hN n hn).2.2.1,?_,hb⟩
    intro n hn
    have a := Metric.mem_ball.mp (hN n hn).2.2.2
    simpa only [Real.dist_eq,sub_zero] using a.le
  have qc : CauchySeq (Q f p) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,h⟩ := tails (ε/4) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn m hm
    rw [Real.dist_eq]
    have bnd (i : ℕ) (hi : N ≤ i) : ε/4 / f i ≤ ε/4 :=
      div_le_self (by positivity) (h.low i hi).1
    exact (h.together n m hn hm).trans_lt (by linarith [bnd n hn, bnd m hm])
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete qc
  have ca : c ≤ A := by
    obtain ⟨N,h⟩ := tails 1 zero_lt_one
    exact ge_of_tendsto hA (eventually_atTop.mpr ⟨N, fun _ hn => h.q_low hn⟩)
  refine ⟨A,hc.trans_le ca,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,h⟩ := tails (ε/4) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  have bd : |Q f p n - A| ≤ ε/4 / f n + ε/4 / f n := by
    apply le_of_tendsto ((hA.const_sub (Q f p n)).abs)
    filter_upwards [eventually_ge_atTop N, hf.eventually (eventually_ge_atTop (f n))] with m hm hm'
    exact (h.together n m hn hm).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity) (h.pos hn) hm'))
  rw [Real.dist_eq,sub_zero]
  have fin := mul_le_mul_of_nonneg_right bd (h.pos hn).le
  rw [← abs_of_pos (h.pos hn), ← abs_mul, abs_of_pos (h.pos hn), sub_mul,
      Q, div_mul_cancel₀ _ (h.pos hn).ne', add_mul, div_mul_cancel₀ _ (h.pos hn).ne'] at fin
  linarith

#print axioms ratio_stability
end Order142
