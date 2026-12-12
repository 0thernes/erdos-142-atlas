import Main
import Cesaro
import Oscillation

open Filter Topology
noncomputable section
namespace Defect142

theorem slow_residual (f : ℕ → ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |f n - f m| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (n : ℝ) ≤ (1+δ)*m → |defectOp f n - defectOp f m| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := hs (ε/17) (by positivity)
  have lim (j : ℕ) : Tendsto (fun x : ℝ => (1+x)^j) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hc := hid.const_add (1:ℝ)
    simpa only [add_zero, one_pow] using hc.pow j
  have good (j : ℕ) : ∀ᶠ x : ℝ in 𝓝[>] 0, (1+x)^j < 1+δ :=
    (lim j).eventually (gt_mem_nhds (by linarith))
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,e1,e4,e9⟩ := (pos.and ((good 1).and ((good 4).and (good 9)))).exists
  refine ⟨x,hx,?_⟩
  intro m n hm hmn h
  have aux (j : ℕ) (hj : j ≠ 0) (he : (1+x)^j < 1+δ) :
      |f (n^j) - f (m^j)| ≤ ε/17 := by
    apply hh _ _ (hm.trans (Nat.le_self_pow hj _)) (Nat.pow_le_pow_left hmn j)
    rw [Nat.cast_pow, Nat.cast_pow]
    calc
      (n : ℝ)^j ≤ ((1+x)*m)^j := pow_le_pow_left₀ (by positivity) h j
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right he.le (by positivity)
  have a := abs_le.mp (aux 1 (by decide) e1)
  simp only [pow_one] at a
  have b := abs_le.mp (aux 4 (by decide) e4)
  have c := abs_le.mp (aux 9 (by decide) e9)
  unfold defectOp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Convergence of signed arithmetic means suffices for the relative asymptotic. -/
theorem mean_criterion (k : ℕ) (hk : 3 ≤ k) (d L : ℝ) (hd : 0 ≤ d) :
    Tendsto (means (defectOp (shifted k d))) atTop (𝓝 L) ↔
    ∃ C : ℝ, 0 ≤ C ∧
      Tendsto (fun n => (rk k n : ℝ) / prediction d L C n) atTop (𝓝 1) :=
  (cesaro_iff _ L (slow_residual _ (slow_shift k hk d hd))).trans (power_criterion k hk d L hd)

#print axioms slow_residual
#print axioms mean_criterion
end Defect142
