import Slope

open Filter Topology

noncomputable section
namespace Order142

/- If the error in the second-order recurrence is at most δ, then
   z - r y = (y/x)(y - r x) + error.
   Use two thresholds r with additive margins +1 and -1. -/

private lemma barriers {x y z δ : ℝ} (hd : 0 < δ) (hx : 0 < x)
    (hy : 1 + δ ≤ δ * y) (he : |z - y^2 / x| ≤ δ) :
    ((1+3*δ)*x + 1 ≤ y → (1+3*δ)*y + 1 ≤ z) ∧
    (y + 1 ≤ (1+2*δ)*x → z + 1 ≤ (1+2*δ)*y) := by
  have e := abs_le.mp he
  have identity (r : ℝ) : y/x * (y-r*x) = y^2/x - r*y := by
    field_simp
  have yp : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hy) hd.le
  constructor
  · intro high
    have h : 1 + δ ≤ y/x := (le_div_iff₀ hx).mpr (by linarith [mul_pos hd hx])
    have b := mul_le_mul h (show 1 ≤ y-(1+3*δ)*x by linarith only [high])
      zero_le_one (div_pos yp hx).le
    rw [identity] at b
    linarith only [e,b]
  · intro low
    by_cases h : 1 + δ ≤ y/x
    · have b := mul_le_mul h (show 1 ≤ (1+2*δ)*x-y by linarith only [low])
        zero_le_one (div_pos yp hx).le
      rw [show (1+2*δ)*x-y = -(y-(1+2*δ)*x) by ring, mul_neg, identity] at b
      linarith only [e,b]
    · have b := mul_le_mul_of_nonneg_right (le_of_not_ge h) yp.le
      rw [div_mul_eq_mul_div, ← sq] at b
      linarith only [e,b,hy]

private lemma sparse_compare (x y : ℕ → ℝ) (A B : ℝ) (hB : 0 < B)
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

/-- Arbitrarily late growth by a fixed factor above one gives eventual
uniform growth when the additive second-order power error vanishes. -/
theorem sparse_growth (f : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) (hf : Tendsto f atTop atTop)
    (ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (hg : ∃ c : ℝ, 1 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * f n ≤ f (n^p))
    (he : Tendsto (fun n => f (n^(p^2)) - (f (n^p))^2 / f n) atTop (𝓝 0)) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop, c * f n ≤ f (n^p) := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,hc,hg⟩ := hg
  let δ := (c-1)/4
  have hd : 0 < δ := by unfold δ; linarith
  have ce : c = 1 + 4*δ := by unfold δ; ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((hf.eventually (eventually_ge_atTop b)).and
      ((hf.eventually (eventually_ge_atTop ((1+δ)/δ))).and
        (he.eventually (Metric.ball_mem_nhds 0 hd)))))
  have large (n : ℕ) (hn : N ≤ n) : 1+δ ≤ δ * f n := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hN n hn).2.2.1
  have pos (n : ℕ) (hn : N ≤ n) : 0 < f n :=
    lt_of_lt_of_le (by positivity) (hN n hn).2.2.1
  have step (n : ℕ) (hn : N ≤ n) :
      ((1+3*δ)*f n + 1 ≤ f (n^p) → (1+3*δ)*f (n^p) + 1 ≤ f ((n^p)^p)) ∧
      (f (n^p) + 1 ≤ (1+2*δ)*f n → f ((n^p)^p) + 1 ≤ (1+2*δ)*f (n^p)) := by
    apply barriers hd (pos _ hn) (large _ (hn.trans (Nat.le_self_pow (by omega) n)))
    rw [← pow_mul, ← sq]
    simpa only [Real.dist_eq,sub_zero] using (Metric.mem_ball.mp (hN n hn).2.2.2).le
  obtain ⟨m,hm,high⟩ := hg N
  rw [ce] at high
  refine ⟨1+δ, by linarith, eventually_atTop.mpr ⟨m, ?_⟩⟩
  intro n hmn
  have hn := hm.trans hmn
  by_contra! low
  let X := fun j : ℕ => m^(p^j)
  let Y := fun j : ℕ => n^(p^j)
  have xge (j : ℕ) : N ≤ X j :=
    hm.trans (Nat.le_self_pow (pow_ne_zero _ (by omega : p ≠ 0)) _)
  have yge (j : ℕ) : N ≤ Y j :=
    hn.trans (Nat.le_self_pow (pow_ne_zero _ (by omega : p ≠ 0)) _)
  have xs (j : ℕ) : X (j+1) = (X j)^p := by unfold X; rw [pow_succ,pow_mul]
  have ys (j : ℕ) : Y (j+1) = (Y j)^p := by unfold Y; rw [pow_succ,pow_mul]
  have high_all (j : ℕ) : (1+3*δ)*f (X j) + 1 ≤ f ((X j)^p) := by
    induction j with
    | zero => simp only [X,pow_zero,pow_one]; linarith only [large m hm,high,hd]
    | succ j ih => rw [xs]; exact (step _ (xge j)).1 ih
  have low_all (j : ℕ) : f ((Y j)^p) + 1 ≤ (1+2*δ)*f (Y j) := by
    induction j with
    | zero => simp only [Y,pow_zero,pow_one]; linarith only [large n hn,low,hd]
    | succ j ih => rw [ys]; exact (step _ (yge j)).2 ih
  have xy (j : ℕ) : f (X j) ≤ 2 * f (Y j) := by
    have hxy : X j ≤ Y j := Nat.pow_le_pow_left hmn _
    linarith only [hb _ _ (hN _ (xge j)).1 hxy, (hN _ (yge j)).2.1]
  have ha' (j : ℕ) : (1+3*δ)*f (X j) ≤ f (X (j+1)) := by
    rw [xs]
    linarith only [high_all j]
  have hb' (j : ℕ) : f (Y (j+1)) ≤ (1+2*δ)*f (Y j) := by
    rw [ys]
    linarith only [low_all j]
  have le := sparse_compare (fun j => f (X j)) (fun j => f (Y j))
    (1+3*δ) (1+2*δ) (by positivity) (fun j => pos _ (xge j))
    (fun j => pos _ (yge j)) xy ha' hb'
  linarith only [hd,le]

#print axioms sparse_growth
end Order142
