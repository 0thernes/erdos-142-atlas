import Identify
import Cesaro

open Filter Topology
namespace Order142

private theorem quotient_estimate {x y u v M e : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hM : 0 ≤ M)
    (hr : |y/x| ≤ M) (hs : |v/u| ≤ M)
    (h1 : |x-u| ≤ e) (h2 : |y-v| ≤ e) :
    |y^2/x - v^2/u| ≤ (M+M)*e + (M*M)*e := by
  have id : y^2/x - v^2/u = (y/x+v/u)*(y-v) - (y/x)*(v/u)*(x-u) := by
    field_simp
    ring
  have sum : |y/x+v/u| ≤ M+M :=
    (abs_add_le _ _).trans (add_le_add hr hs)
  have prod : |(y/x)*(v/u)| ≤ M*M := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) hM
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul ((y/x)*(v/u))]
  exact add_le_add (mul_le_mul sum h2 (abs_nonneg _) (by positivity))
    (mul_le_mul prod h1 (abs_nonneg _) (by positivity))

/-- Bounded power ratios preserve local oscillation for the nonlinear
curvature, so signed Cesàro convergence detects its pointwise limit. -/
theorem smooth (f : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) (hf : Tendsto f atTop atTop)
    (hb : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, f (n^p) ≤ M * f n)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε) :
    Tendsto (Defect142.means (curvature f p)) atTop (𝓝 0) ↔
    Tendsto (curvature f p) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := hb
  have mp : 0 < M := by linarith
  have pp : p ≠ 0 := by omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hf.eventually_gt_atTop 0).and hb)
  have ratio (m : ℕ) (hm : N ≤ m) : |f (m^p) / f m| ≤ M := by
    have a := (hN m hm).1
    have b := (hN (m^p) (hm.trans (Nat.le_self_pow pp m))).1
    rw [abs_of_pos (div_pos b a)]
    exact (div_le_iff₀ a).mpr (hN m hm).2
  apply Defect142.cesaro_iff
  intro ε hε
  let e := ε / (1+(M+M)+M*M)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,osc⟩ := hs e ep
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have good (j : ℕ) : ∀ᶠ x : ℝ in 𝓝[>] 0, (1+x)^j < 1+δ := by
    have lim : Tendsto (fun x : ℝ => (1+x)^j) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero, one_pow] using (hid.const_add (1:ℝ)).pow j
    exact lim.eventually (gt_mem_nhds (by linarith))
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/((N:ℝ)+1) :=
    hid.eventually (gt_mem_nhds (by positivity))
  obtain ⟨x,hx,small,e1,ep1,ep2⟩ :=
    (pos.and (small.and ((good 1).and ((good p).and (good (p^2)))))).exists
  refine ⟨x,hx,?_⟩
  intro m n hm hmn h
  by_cases hn : N ≤ m
  · have aux (j : ℕ) (hj : j ≠ 0) (he : (1+x)^j < 1+δ) :
        |f (n^j) - f (m^j)| ≤ e := by
      apply osc _ _ (hm.trans (Nat.le_self_pow hj _)) (Nat.pow_le_pow_left hmn j)
      rw [Nat.cast_pow, Nat.cast_pow]
      calc
        (n : ℝ)^j ≤ ((1+x)*m)^j := pow_le_pow_left₀ (by positivity) h j
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right he.le (by positivity)
    have a := aux 1 (by decide) e1
    simp only [pow_one] at a
    have b := aux p pp ep1
    have c := aux (p^2) (by positivity) ep2
    have nn := hn.trans hmn
    have d := quotient_estimate (hN n nn).1 (hN m hn).1 mp.le (ratio n nn) (ratio m hn) a b
    unfold curvature
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    refine (add_le_add c d).trans ?_
    have eq : (1+(M+M)+M*M) * e = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [eq]
  · have s := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp small
    have l : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
    have u : (n:ℝ) < m+1 := by linarith [mul_le_mul_of_nonneg_left l hx.le]
    have u' : n < m+1 := by exact_mod_cast u
    have eq : m = n := by omega
    rw [eq, sub_self, abs_zero]
    exact hε.le

#print axioms smooth

end Order142
