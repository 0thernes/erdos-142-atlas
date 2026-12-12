import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity from fourth and ninth powers

Record a logarithmic scale if it multiplies both coordinates
`(√(log n), v n)` by the same positive factor, taking each data point
to a data point. Differences of scales form an additive subgroup. The
two given dilations force density because powers of 2 and 3 cannot agree.
-/

namespace Defect142

open Real

private noncomputable def size (n : ℕ) : ℝ := √(log (n : ℝ))

private def Scale (v : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 2 ≤ m ∧
    size m = exp x * size n ∧ v m = exp x * v n

private theorem zeroScale (v : ℕ → ℝ) : Scale v 0 := by
  intro n hn
  exact ⟨n, hn, by simp, by simp⟩

private theorem sumScale {v : ℕ → ℝ} {x y : ℝ}
    (hx : Scale v x) (hy : Scale v y) : Scale v (x + y) := by
  intro n hn
  obtain ⟨m, hm, em, fm⟩ := hy n hn
  obtain ⟨p, hp, ep, fp⟩ := hx m hm
  exact ⟨p, hp, by rw [ep, em, exp_add, mul_assoc], by rw [fp, fm, exp_add, mul_assoc]⟩

private def ratios (v : ℕ → ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ u w, Scale v u ∧ Scale v w ∧ x = u - w}
  zero_mem' := ⟨0, 0, zeroScale v, zeroScale v, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,w,hu,hw,rfl⟩ ⟨s,t,hs,ht,rfl⟩
    exact ⟨u+s, w+t, sumScale hu hs, sumScale hw ht, by ring⟩
  neg_mem' := by
    rintro _ ⟨u,w,hu,hw,rfl⟩
    exact ⟨w,u,hw,hu,by ring⟩

private theorem scale_mem {v : ℕ → ℝ} {x : ℝ} (hx : Scale v x) :
    x ∈ ratios v :=
  ⟨x, 0, hx, zeroScale v, by simp⟩

private theorem scale_power {v : ℕ → ℝ} (d : ℕ) (hd : 0 < d)
    (h : ∀ n, v (n ^ (d^2)) = d * v n) : Scale v (log d) := by
  intro n hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < n ^ (d^2) :=
    Nat.one_lt_pow (by positivity) (by omega)
  refine ⟨n^(d^2), by omega, ?_, ?_⟩
  · unfold size
    rw [Nat.cast_pow, log_pow, Nat.cast_pow, sqrt_mul (by positivity),
      sqrt_sq hd'.le, exp_log hd']
  · rw [h, exp_log hd']

private theorem generated {S : AddSubgroup ℝ} {a x : ℝ}
    (ha : IsLeast {g | g ∈ S ∧ 0 < g} a) (hx : x ∈ S) (hpos : 0 < x) :
    ∃ k : ℕ, k ≠ 0 ∧ x = (k : ℝ) * a := by
  have h : 0 < a := ha.1.2
  let k := ⌊x/a⌋₊
  have lo : (k : ℝ) * a ≤ x := (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  have hi : x < ((k : ℝ)+1)*a := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
  have eq : x = (k : ℝ)*a := by
    refine le_antisymm ?_ lo
    by_contra! hl
    have hk := S.nsmul_mem ha.1.1 k
    rw [nsmul_eq_mul] at hk
    have bad : a ≤ x - (k : ℝ)*a := ha.2 ⟨S.sub_mem hx hk, sub_pos.mpr hl⟩
    linarith
  exact ⟨k, fun e => by rw [e, Nat.cast_zero, zero_mul] at eq; linarith, eq⟩

private theorem dense23 (S : AddSubgroup ℝ)
    (h2 : log 2 ∈ S) (h3 : log 3 ∈ S) : Dense (S : Set ℝ) := by
  have p2 : 0 < log 2 := log_pos (by norm_num)
  have p3 : 0 < log 3 := log_pos (by norm_num)
  refine S.dense_of_no_min ?_ ?_
  · intro he
    rw [he, AddSubgroup.mem_bot] at h2
    linarith
  · rintro ⟨a,ha⟩
    obtain ⟨i,_,ei⟩ := generated ha h2 p2
    obtain ⟨j,hj,ej⟩ := generated ha h3 p3
    have hlog : log ((2 : ℝ)^j) = log ((3 : ℝ)^i) := by
      rw [log_pow, log_pow, ei, ej]
      ring
    have eq : (2 : ℝ)^j = (3 : ℝ)^i := by
      simpa only [exp_log (by positivity : 0 < (2 : ℝ)^j),
        exp_log (by positivity : 0 < (3 : ℝ)^i)] using congrArg exp hlog
    have en : (2 : ℕ)^j = 3^i := by exact_mod_cast eq
    have dvd : (2 : ℕ) ∣ 3^i := en ▸ (dvd_pow_self 2 hj)
    exact (by decide : ¬(2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow dvd)

private theorem oneNat {n : ℕ} (hn : 2 ≤ n) : 1 < (n : ℝ) := by
  exact_mod_cast (show 1 < n by omega)

private theorem positiveSize {n : ℕ} (hn : 2 ≤ n) : 0 < size n :=
  Real.sqrt_pos.2 (log_pos (oneNat hn))

private theorem orderSize {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : size n < size m) : n ≤ m := by
  have hlog := (sqrt_lt_sqrt_iff (log_pos (oneNat hn)).le).mp h
  have hnm := (log_lt_log_iff (lt_trans zero_lt_one (oneNat hn))
    (lt_trans zero_lt_one (oneNat hm))).mp hlog
  exact_mod_cast hnm.le

private theorem ratioComparison {v : ℕ → ℝ} (hm : Monotone v)
    (hv : ∀ n, 0 ≤ v n) (hd : Dense (ratios v : Set ℝ))
    {n m : ℕ} (hn : 2 ≤ n) (hm' : 2 ≤ m) : v n / size n ≤ v m / size m := by
  have pn := positiveSize hn
  have pm := positiveSize hm'
  by_contra! bad
  have h := (div_lt_div_iff₀ pm pn).mp bad
  have vp : 0 < v n := by
    by_contra! hvn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hvn pm.le))
      (lt_of_le_of_lt (mul_nonneg (hv m) pn.le) h)
  have gap : v m / v n < size m / size n := by
    rw [div_lt_div_iff₀ vp pn, mul_comm (size m)]
    exact h
  obtain ⟨r,hr,hr'⟩ := exists_between gap
  have rp : 0 < r := lt_of_le_of_lt (div_nonneg (hv m) vp.le) hr
  obtain ⟨x,hx,l,u⟩ := hd.exists_between (log_lt_log rp hr')
  have lo : v m / v n < exp x := by
    have t := exp_lt_exp.mpr l
    rw [exp_log rp] at t
    exact hr.trans t
  have hi : exp x < size m / size n := by
    have t := exp_lt_exp.mpr u
    rwa [exp_log (div_pos pm pn)] at t
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  rw [exp_sub] at lo hi
  obtain ⟨i,pi,si,vi⟩ := ha n hn
  obtain ⟨j,pj,sj,vj⟩ := hb m hm'
  have ij : size i < size j := by
    rw [si, sj, mul_comm (exp b)]
    exact (div_lt_div_iff₀ (exp_pos b) pn).mp hi
  have le := hm (orderSize pi pj ij)
  rw [vi, vj, mul_comm (exp b)] at le
  exact (not_lt_of_ge le) ((div_lt_div_iff₀ vp (exp_pos b)).mp lo)

/-- Monotonicity and two exact dilation identities force a single coefficient. -/
theorem rigid (v : ℕ → ℝ) (hm : Monotone v)
    (hp : ∀ n, v (n^4) = 2 * v n) (hq : ∀ n, v (n^9) = 3 * v n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → v n = C * Real.sqrt (Real.log (n : ℝ)) := by
  have hv : ∀ n, 0 ≤ v n := by
    intro n
    have h := hp 0
    norm_num at h
    linarith [hm (Nat.zero_le n)]
  have hd : Dense (ratios v : Set ℝ) := by
    apply dense23
    · apply scale_mem
      simpa using scale_power (v := v) 2 (by decide) (by norm_num; exact hp)
    · apply scale_mem
      simpa using scale_power (v := v) 3 (by decide) (by norm_num; exact hq)
  have h2 : 2 ≤ (2 : ℕ) := le_rfl
  refine ⟨v 2 / size 2, div_nonneg (hv 2) (positiveSize h2).le, ?_⟩
  intro n hn
  exact (div_eq_iff (positiveSize hn).ne').mp
    (le_antisymm (ratioComparison hm hv hd hn h2) (ratioComparison hm hv hd h2 hn))

#print axioms rigid

end Defect142
