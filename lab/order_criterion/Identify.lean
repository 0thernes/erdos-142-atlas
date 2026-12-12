import GeneralRigid
import Linear
import Calibrate
import Slope
import Converse

open Filter Topology
noncomputable section
namespace Order142

def curvature (f : ℕ → ℝ) (p n : ℕ) :=
  f (n^(p^2)) - (f (n^p))^2 / f n

def LowerGrowth (f : ℕ → ℝ) (p : ℕ) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop, c * f n ≤ f (n^p)

/-- Once the loss grows at squares it must also grow at cubes. -/
theorem cube_growth (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (hg : LowerGrowth f 2) : LowerGrowth f 3 := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,hc,hg⟩ := hg
  refine ⟨(1+c)/2,by linarith,?_⟩
  filter_upwards [hg, eventually_ge_atTop 2,
    hf.eventually_gt_atTop (2*b/(c-1))] with n hn h2 hl
  have h := hb (n^2) (n^3) (h2.trans (Nat.le_self_pow (by decide) n))
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [div_lt_iff₀ (by linarith : 0 < c-1)] at hl
  linarith

/-- Recover the unknown exponent and coefficient from the two curvature limits. -/
theorem identify (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (ha : ∃ b : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → f m ≤ f n + b)
    (hg : LowerGrowth f 2)
    (h2 : Tendsto (curvature f 2) atTop (𝓝 0))
    (h3 : Tendsto (curvature f 3) atTop (𝓝 0)) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧
      Tendsto (fun n => f n - C * Real.log (n : ℝ) ^ t) atTop (𝓝 0) := by
  obtain ⟨A,hA,hp⟩ := ratio_stability f 2 (by decide) hf ha hg h2
  obtain ⟨B,hB,hq⟩ := ratio_stability f 3 (by decide) hf ha (cube_growth f hf ha hg) h3
  obtain ⟨v,hm,h4,hv⟩ := linear f 2 (by decide) A hA ha hp
  have hh : Tendsto (fun n => v (n^3) - B * v n) atTop (𝓝 0) := by
    have h := (hq.sub (hv.comp (tendsto_pow_atTop (α := ℕ) (by decide : 3 ≠ 0)))).add
      (hv.const_mul B)
    rw [show (0:ℝ)-0+B*0=0 by ring] at h
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring
  have h9 := exact_second v A B hA h4 hh
  obtain ⟨m,hM,hfM,hvM⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((hf.eventually_gt_atTop 1).and (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have mp : 0 < v m := by linarith
  obtain ⟨t,ht,pa,pb⟩ := calibrate v hm m hM mp A B hA hB h4 h9
  obtain ⟨C,hC,form⟩ := rigid t ht v hm
    (by rw [pa]; exact h4) (by rw [pb]; exact h9)
  have cp : 0 < C := by
    by_contra! hc
    rw [form m hM, le_antisymm hc hC, zero_mul] at mp
    exact lt_irrefl _ mp
  refine ⟨C,t,cp,ht,hv.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [form n hn]

#print axioms cube_growth
#print axioms identify
end Order142
