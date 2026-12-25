import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import ExactScaleTransfer

namespace ExactBehrendScale

/-- Loss interpolation between sampled scales, for monotone positive integer counts. -/
theorem log_loss_interpolate (r : Nat → Nat) (q K N : Nat)
    (hq : 0 < q) (hK : 0 < K) (hKN : K <= N) (hN : N <= q*K)
    (mono : Monotone r) (hrK : 0 < r K) :
    Real.log ((N:ℝ)/(r N:ℝ)) <= Real.log ((K:ℝ)/(r K:ℝ)) + Real.log (q:ℝ) := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have hrKR : 0 < (r K:ℝ) := by exact_mod_cast hrK
  have hrle : (r K:ℝ) <= (r N:ℝ) := by exact_mod_cast mono hKN
  have hrNR : 0 < (r N:ℝ) := lt_of_lt_of_le hrKR hrle
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le hK hKN)
  have hNR' : (N:ℝ) <= (q:ℝ)*(K:ℝ) := by exact_mod_cast hN
  have hratio : (N:ℝ)/(r N:ℝ) <= (q:ℝ)*((K:ℝ)/(r K:ℝ)) := by
    calc
      _ <= ((q:ℝ)*(K:ℝ))/(r N:ℝ) := div_le_div_of_nonneg_right hNR' hrNR.le
      _ <= ((q:ℝ)*(K:ℝ))/(r K:ℝ) := div_le_div_of_nonneg_left (by positivity) hrKR hrle
      _ = _ := mul_div_assoc _ _ _
  calc
    _ <= Real.log ((q:ℝ)*((K:ℝ)/(r K:ℝ))) := Real.log_le_log (by positivity) hratio
    _ = _ := by rw [Real.log_mul hqR.ne' (by positivity : 0 < (K:ℝ)/(r K:ℝ)).ne']; ring

/-- A sqrt-log loss estimate on one sampled scale therefore transfers with only additive log q. -/
theorem sqrt_loss_interpolate (r : Nat → Nat) (q K N : Nat) (A : ℝ)
    (hq : 0 < q) (hK : 0 < K) (hKN : K <= N) (hN : N <= q*K)
    (mono : Monotone r) (hrK : 0 < r K) (hA : 0 <= A)
    (hbound : Real.log ((K:ℝ)/(r K:ℝ)) <= A*Real.sqrt (Real.log (K:ℝ))) :
    Real.log ((N:ℝ)/(r N:ℝ)) <= A*Real.sqrt (Real.log (N:ℝ)) + Real.log (q:ℝ) := by
  have hlog : Real.log (K:ℝ) <= Real.log (N:ℝ) :=
    Real.log_le_log (by exact_mod_cast hK) (by exact_mod_cast hKN)
  exact le_trans (log_loss_interpolate r q K N hq hK hKN hN mono hrK)
    (add_le_add (le_trans hbound (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hA)) le_rfl)

#print axioms log_loss_interpolate
#print axioms sqrt_loss_interpolate
/-- Entire integer grid: all sampled power bounds extend to every positive N. -/
theorem sqrt_loss_allN (r : Nat → Nat) (q N : Nat) (A : ℝ)
    (hq : 2 <= q) (hN : 1 <= N) (mono : Monotone r) (hA : 0 <= A)
    (hpos : ∀ k : Nat, 0 < r (q^k))
    (hbound : ∀ k : Nat,
      Real.log (((q^k:Nat):ℝ)/(r (q^k):ℝ)) <= A*Real.sqrt (Real.log ((q^k:Nat):ℝ))) :
    Real.log ((N:ℝ)/(r N:ℝ)) <= A*Real.sqrt (Real.log (N:ℝ)) + Real.log (q:ℝ) := by
  obtain ⟨k,hlo,hhi⟩ := ExactScaleTransfer.power_bracket q N hq hN
  have hk : 0 < q^k := Nat.pow_pos (by omega)
  have hmul : N <= q*(q^k) := by
    rw [Nat.pow_succ, Nat.mul_comm] at hhi
    exact Nat.le_of_lt hhi
  exact sqrt_loss_interpolate r q (q^k) N A (by omega) hk hlo hmul mono (hpos k) hA (hbound k)

/-- Explicit finite threshold absorbs the interpolation loss into epsilon sqrt(log N). -/
theorem absorb_grid_loss (A e Q X L : ℝ) (he : 0 < e) (hQ : 0 <= Q)
    (hX : (Q/e)^2 <= X) (hL : L <= A*Real.sqrt X + Q) :
    L <= (A+e)*Real.sqrt X := by
  have hq : 0 <= Q/e := div_nonneg hQ he.le
  have hs : Q/e <= Real.sqrt X := by
    have h := Real.sqrt_le_sqrt hX
    rwa [Real.sqrt_sq hq] at h
  have hqm : Q <= e*Real.sqrt X := by
    have hh := (div_le_iff₀ he).mp hs
    simpa [mul_comm] using hh
  calc
    L <= A*Real.sqrt X + Q := hL
    _ <= A*Real.sqrt X + e*Real.sqrt X := add_le_add le_rfl hqm
    _ = _ := by ring

#print axioms sqrt_loss_allN
#print axioms absorb_grid_loss
open Filter in
/-- An eventual fixed-base grid loss bound implies every slightly larger coefficient eventually.
The coefficient here is for natural logarithms, not the catalogue's binary logarithm. -/
theorem sqrt_loss_eventually (r : Nat → Nat) (q m : Nat) (A e : ℝ)
    (hq : 2 <= q) (mono : Monotone r) (hA : 0 <= A) (he : 0 < e)
    (hpos : ∀ k : Nat, m <= k → 0 < r (q^k))
    (hbound : ∀ k : Nat, m <= k →
      Real.log (((q^k:Nat):ℝ)/(r (q^k):ℝ)) <= A*Real.sqrt (Real.log ((q^k:Nat):ℝ))) :
    ∀ᶠ N : Nat in atTop,
      Real.log ((N:ℝ)/(r N:ℝ)) <= (A+e)*Real.sqrt (Real.log (N:ℝ)) := by
  let M := max (q^m) (max 1 (Nat.ceil (Real.exp ((Real.log (q:ℝ)/e)^2))))
  filter_upwards [eventually_ge_atTop M] with N hNM
  have hmN : q^m <= N := le_trans (le_max_left _ _) hNM
  have hN : 1 <= N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNM
  obtain ⟨k,hlo,hhi⟩ := ExactScaleTransfer.power_bracket q N hq hN
  have hkm : m <= k := by
    by_contra h
    have hpow : q^(k+1) <= q^m := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hk : 0 < q^k := Nat.pow_pos (by omega)
  have hmul : N <= q*(q^k) := by
    rw [Nat.pow_succ, Nat.mul_comm] at hhi
    exact Nat.le_of_lt hhi
  have hL := sqrt_loss_interpolate r q (q^k) N A (by omega) hk hlo hmul mono (hpos k hkm) hA (hbound k hkm)
  have hceil : Nat.ceil (Real.exp ((Real.log (q:ℝ)/e)^2)) <= N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNM
  have hExp : Real.exp ((Real.log (q:ℝ)/e)^2) <= (N:ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlog : (Real.log (q:ℝ)/e)^2 <= Real.log (N:ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))).mpr hExp
  have hQ : 0 <= Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 <= q by omega))
  exact absorb_grid_loss A e _ _ _ he hQ hlog hL

#print axioms sqrt_loss_eventually
open Filter in
/-- Zero-constant route: sub-sqrt-log loss on a fixed geometric grid implies it on all scales.
This supplies a transfer theorem, not the premise for the actual progression-free extremal count. -/
theorem zero_loss_route (r : Nat → Nat) (q : Nat)
    (hq : 2 <= q) (mono : Monotone r) (hpos : ∀ k : Nat, 0 < r (q^k))
    (hgrid : ∀ a : ℝ, 0 < a → ∃ m : Nat, ∀ k : Nat, m <= k →
      Real.log (((q^k:Nat):ℝ)/(r (q^k):ℝ)) <= a*Real.sqrt (Real.log ((q^k:Nat):ℝ))) :
    ∀ e : ℝ, 0 < e → ∀ᶠ N : Nat in atTop,
      Real.log ((N:ℝ)/(r N:ℝ)) <= e*Real.sqrt (Real.log (N:ℝ)) := by
  intro e he
  have hh : 0 < e/2 := by positivity
  obtain ⟨m,hm⟩ := hgrid (e/2) hh
  have h := sqrt_loss_eventually r q m (e/2) (e/2) hq mono hh.le hh (fun k _ => hpos k) hm
  have heq : e/2+e/2 = e := by ring
  simpa only [heq] using h

#print axioms zero_loss_route
end ExactBehrendScale



