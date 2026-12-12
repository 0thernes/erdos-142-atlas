import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp dyadic sampling of logarithmic deficits for progression-free sets

Alexander Stephen Donahue, Independent Researcher, Spokane, Washington.
ORCID 0009-0006-8168-9648.

The main comparisons are IntervalSampling.interval_comparison,
IntervalSampling.zero_criterion and IntervalSampling.exact_factor.
The function AP3Tail.ratio uses the natural logarithm for its numerator
and the square root of a base-two logarithm for its denominator.
Both limsups concern natural numbers tending to infinity.
-/

/-! ## Product -/
section
/-!
Interval extremal numbers for three-term arithmetic progressions.

The coordinates are 0,...,N-1. The product construction doubles the
low digit's radix so that a three-term progression cannot carry.
-/

namespace AP3

noncomputable section

def Free (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + z = 2 * y → x = z

private theorem has_optimum (N : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧ Free s ∧
      ∀ t : Finset ℕ, t ⊆ Finset.range N → Free t → t.card ≤ s.card := by
  classical
  let family := (Finset.range N).powerset.filter Free
  have h : family.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [Free]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image family Finset.card h
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  refine ⟨s, Finset.mem_powerset.mp hs₁, hs₂, ?_⟩
  intro t ht ft
  exact hmax t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,ft⟩)

/-- Maximum cardinality of a three-term-progression-free subset of the interval. -/
def r3 (N : ℕ) : ℕ := (Classical.choose (has_optimum N)).card

theorem extremizer (N : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧ Free s ∧ s.card = r3 N := by
  have h := Classical.choose_spec (has_optimum N)
  exact ⟨_, h.1, h.2.1, rfl⟩

theorem card_le {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range N) (hf : Free s) :
    s.card ≤ r3 N := (Classical.choose_spec (has_optimum N)).2.2 s hs hf

theorem r3_mono : Monotone r3 := by
  intro m n h
  obtain ⟨s, hs, fs, hc⟩ := extremizer m
  rw [← hc]
  refine card_le ?_ fs
  intro x hx
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hs hx)) h)

theorem r3_le (N : ℕ) : r3 N ≤ N := by
  obtain ⟨s, hs, _, hc⟩ := extremizer N
  rw [← hc]
  simpa only [Finset.card_range] using Finset.card_le_card hs

theorem r3_pos {N : ℕ} (h : 0 < N) : 0 < r3 N := by
  have h₁ : ({0} : Finset ℕ) ⊆ Finset.range N := by
    exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr h)
  have h₂ : Free {0} := by simp [Free]
  exact lt_of_lt_of_le (by simp) (card_le h₁ h₂)

theorem r3_one : r3 1 = 1 := by
  have := r3_pos (N := 1) (by decide)
  have := r3_le 1
  omega

/-- Partition an optimal set into its left and right intervals.
Translate the right piece before comparing its size with the maximum. -/
theorem interval_add (M N : ℕ) : r3 (M+N) ≤ r3 M + r3 N := by
  obtain ⟨s, hs, hf, hc⟩ := extremizer (M+N)
  let l := s.filter (fun x => x < M)
  let r := s.filter (fun x => ¬x < M)
  have left : l.card ≤ r3 M := by
    apply card_le
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x hx y hy z hz h
      exact hf x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        z (Finset.mem_filter.mp hz).1 h
  have inj : Set.InjOn (fun x => x-M) (r : Set ℕ) := by
    intro x hx y hy h
    have := (Finset.mem_filter.mp (show x ∈ r from hx)).2
    have := (Finset.mem_filter.mp (show y ∈ r from hy)).2
    change x-M = y-M at h
    omega
  have right : r.card ≤ r3 N := by
    rw [← Finset.card_image_of_injOn inj]
    apply card_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      have h := Finset.mem_range.mp (hs hx₁)
      apply Finset.mem_range.mpr
      omega
    · intro a ha b hb c hc' h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
      have e := hf x hx₁ y hy₁ z hz₁ (by omega)
      omega
  have sizes : l.card + r.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun x => x < M)
  omega

private theorem split_digits {d a b c e : ℕ} (hb : b < d) (he : e < d)
    (h : d*a+b = d*c+e) : a = c ∧ b = e := by
  rcases lt_trichotomy a c with h'|h'|h'
  · have h₁ := Nat.mul_le_mul_left d (show a+1 ≤ c from h')
    rw [Nat.mul_add, Nat.mul_one] at h₁
    omega
  · subst c
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · have h₁ := Nat.mul_le_mul_left d (show c+1 ≤ a from h')
    rw [Nat.mul_add, Nat.mul_one] at h₁
    omega

theorem padded_product (M N : ℕ) : r3 M * r3 N ≤ r3 ((2*N)*M) := by
  obtain ⟨s, hs, fs, cs⟩ := extremizer M
  obtain ⟨t, ht, ft, ct⟩ := extremizer N
  let code (p : ℕ × ℕ) := (2*N)*p.1 + p.2
  have lo {p : ℕ × ℕ} (hp : p ∈ s ×ˢ t) : p.2 < N :=
    Finset.mem_range.mp (ht (Finset.mem_product.mp hp).2)
  have inj : Set.InjOn code ((s ×ˢ t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    have h₁ := lo hp
    have h₂ := lo hq
    unfold code at h
    obtain ⟨e,f⟩ := split_digits (by omega) (by omega) h
    exact Prod.ext e f
  rw [← cs, ← ct, ← Finset.card_product, ← Finset.card_image_of_injOn inj]
  apply card_le
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hi := Finset.mem_range.mp (hs (Finset.mem_product.mp hp).1)
    have h := Nat.mul_le_mul_left (2*N) (show p.1 + 1 ≤ M from hi)
    rw [Nat.mul_add, Nat.mul_one] at h
    have := lo hp
    apply Finset.mem_range.mpr
    unfold code
    omega
  · intro a ha b hb c hc h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
    have hp' := lo hp
    have hq' := lo hq
    have hr' := lo hr
    have aligned : (2*N)*(p.1+r.1) + (p.2+r.2) = (2*N)*(2*q.1) + 2*q.2 := by
      calc
        _ = code p + code r := by unfold code; ring
        _ = 2 * code q := h
        _ = _ := by unfold code; ring
    obtain ⟨e,f⟩ := split_digits (by omega) (by omega) aligned
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hq
    obtain ⟨hr₁,hr₂⟩ := Finset.mem_product.mp hr
    exact congrArg code (Prod.ext (fs _ hp₁ _ hq₁ _ hr₁ e) (ft _ hp₂ _ hq₂ _ hr₂ f))

theorem dyadic_product (m n : ℕ) (hn : 1 ≤ n) :
    r3 (2^m) * r3 (2^(n-1)) ≤ r3 (2^(m+n)) := by
  have h : 2 * 2^(n-1) = (2:ℕ)^n := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  rw [pow_add, mul_comm ((2:ℕ)^m), ← h]
  exact padded_product (2^m) (2^(n-1))

theorem dyadic_upper (m : ℕ) : r3 (2^(m+1)) ≤ 2 * r3 (2^m) := by
  rw [pow_succ, mul_two, two_mul]
  exact interval_add (2^m) (2^m)

theorem dyadic_pos (m : ℕ) : 0 < r3 (2 ^ m) :=
  r3_pos (by positivity)

theorem dyadic_real_pos (m : ℕ) : 0 < (r3 (2 ^ m) : ℝ) :=
  Nat.cast_pos.mpr (dyadic_pos m)

/-- Dyadic logarithmic deficit of the actual interval extremal function. -/
def loss (m : ℕ) : ℝ := (m : ℝ) * Real.log 2 - Real.log (r3 (2^m) : ℝ)

theorem loss_eq (m : ℕ) : loss m = Real.log ((2 : ℝ)^m / (r3 (2^m) : ℝ)) := by
  rw [Real.log_div (by positivity) (dyadic_real_pos m).ne', Real.log_pow]
  rfl

@[simp] theorem loss_zero : loss 0 = 0 := by
  simp [loss, r3_one]

theorem loss_nonneg (m : ℕ) : 0 ≤ loss m := by
  have h := Real.log_le_log (dyadic_real_pos m)
    (Nat.cast_le.mpr (r3_le (2 ^ m)))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  exact sub_nonneg.mpr h

theorem loss_mono_step (m : ℕ) : loss m ≤ loss (m+1) := by
  have h := Real.log_le_log (dyadic_real_pos (m+1))
    (Nat.cast_le.mpr (dyadic_upper m))
  rw [Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by positivity) (dyadic_real_pos m).ne'] at h
  unfold loss
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem loss_mono : Monotone loss := monotone_nat_of_le_succ loss_mono_step

theorem loss_step_bound (m : ℕ) : loss (m+1) ≤ loss m + Real.log 2 := by
  have le : 2^m ≤ (2:ℕ)^(m+1) := by rw [pow_succ]; omega
  have h := Real.log_le_log (dyadic_real_pos m) (Nat.cast_le.mpr (r3_mono le))
  unfold loss
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- The one lost binary digit costs exactly the additive allowance log 2. -/
theorem loss_shift (m n : ℕ) : loss (m+(n+1)) ≤ loss m + loss n + Real.log 2 := by
  have h₀ : r3 (2^m) * r3 (2^n) ≤ r3 (2^(m+(n+1))) := by
    simpa using dyadic_product m (n+1) (Nat.succ_pos n)
  have h₁ : (r3 (2^m) : ℝ) * (r3 (2^n) : ℝ) ≤ (r3 (2^(m+(n+1))) : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr h₀
  have h := Real.log_le_log (mul_pos (dyadic_real_pos m) (dyadic_real_pos n)) h₁
  rw [Real.log_mul (dyadic_real_pos m).ne' (dyadic_real_pos n).ne'] at h
  unfold loss
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

theorem loss_add (m n : ℕ) : loss (m+n) ≤ loss m + loss n + Real.log 2 := by
  exact le_trans (loss_mono (show m+n ≤ m+(n+1) by omega)) (loss_shift m n)

#print axioms extremizer
#print axioms card_le
#print axioms r3_mono
#print axioms interval_add
#print axioms padded_product
#print axioms dyadic_product
#print axioms dyadic_upper
#print axioms loss_eq
#print axioms loss_zero
#print axioms loss_nonneg
#print axioms loss_mono
#print axioms loss_shift
#print axioms loss_add

end

end AP3
end

/-! ## Scale -/
section
/-! Sparse sampling on powers of two. The integer certificate is checked in the kernel. -/
noncomputable section
open Real
namespace SparseScale
set_option maxHeartbeats 5000000

def coeff : ℝ := 7507322285142 / 10000000000000
def rate (z : ℕ) : ℝ := z / 10000000000000000

def Fit (F : ℕ → ℝ) (b : ℕ) (A : ℝ) (t z : ℕ) : Prop :=
  F (t*b) ≤ rate z * A

variable {F : ℕ → ℝ} {b : ℕ} {A : ℝ}

theorem join (add : ∀ m n, F (m+n) ≤ F m + F n)
    {m n z v : ℕ} (h : Fit F b A m z) (k : Fit F b A n v) :
    Fit F b A (m+n) (z+v) := by
  unfold Fit at *
  rw [Nat.add_mul]
  refine (add _ _).trans ((add_le_add h k).trans_eq ?_)
  unfold rate
  rw [Nat.cast_add]
  ring

theorem coin (ha : 0 ≤ A)
    (h : ∀ i : ℕ, i ≤ 40 → F (2^i*b) ≤ √((2:ℝ)^i)*A)
    (i z : ℕ) (hi : i ≤ 40) (hz : (2:ℝ)^i ≤ (rate z)^2) :
    Fit F b A (2^i) z := by
  have hz' : √((2:ℝ)^i) ≤ rate z := by
    have hh := Real.sqrt_le_sqrt hz
    rwa [Real.sqrt_sq (by unfold rate; positivity : 0 ≤ rate z)] at hh
  exact (h i hi).trans (mul_le_mul_of_nonneg_right hz' ha)

theorem price {n lo hi z : ℕ} {K : ℝ} (hk : 0 ≤ K)
    (mono : Monotone F) (hl : lo*b ≤ n) (hu : n ≤ hi*b)
    (h : Fit F b (K * √(b:ℝ)) hi z)
    (hp : (coeff * rate z)^2 ≤ (lo:ℝ)) :
    coeff * F n ≤ K * √(n:ℝ) := by
  have ht : coeff * rate z ≤ √(lo:ℝ) := by
    have hh := Real.sqrt_le_sqrt hp
    rwa [Real.sqrt_sq (by unfold coeff rate; positivity : 0 ≤ coeff * rate z)] at hh
  have cast : (lo:ℝ)*b ≤ n := by exact_mod_cast hl
  calc
    coeff * F n ≤ coeff * (rate z * (K * √(b:ℝ))) :=
      mul_le_mul_of_nonneg_left ((mono hu).trans h) (by unfold coeff; positivity)
    _ = K * ((coeff * rate z) * √(b:ℝ)) := by ring
    _ ≤ K * (√(lo:ℝ) * √(b:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _)) hk
    _ ≤ K * √(n:ℝ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ (lo:ℝ))]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cast) hk

theorem octave {n : ℕ} {K : ℝ} (hk : 0 ≤ K)
    (mono : Monotone F) (add : ∀ m n, F (m+n) ≤ F m + F n)
    (hl : 549755813888*b ≤ n) (hu : n ≤ 1099511627776*b)
    (h : ∀ i : ℕ, i ≤ 40 → F (2^i*b) ≤ √((2:ℝ)^i)*(K * √(b:ℝ))) :
    coeff * F n ≤ K * √(n:ℝ) := by
  have C := coin (by positivity : 0 ≤ K * √(b:ℝ)) h
  have u0 := C 0 10000000000000000 (by decide) (by norm_num [rate])
  have u4 := C 4 40000000000000000 (by decide) (by norm_num [rate])
  have u8 := C 8 160000000000000000 (by decide) (by norm_num [rate])
  have u13 := C 13 905096679918780864 (by decide) (by norm_num [rate])
  have u18 := C 18 5120000000000000000 (by decide) (by norm_num [rate])
  have u27 := C 27 115852375029603950592 (by decide) (by norm_num [rate])
  have u30 := C 30 327680000000000000000 (by decide) (by norm_num [rate])
  have u35 := C 35 1853638000473663209472 (by decide) (by norm_num [rate])
  have u36 := C 36 2621440000000000000000 (by decide) (by norm_num [rate])
  have u39 := C 39 7414552001894652837888 (by decide) (by norm_num [rate])
  have u40 := C 40 10485760000000000000000 (by decide) (by norm_num [rate])
  have h1 : Fit F b (K * √(b:ℝ)) 584115552256 9268190002368316047360 := (join add u35 u39)
  by_cases e1 : n ≤ 584115552256*b
  · exact price hk mono hl e1 h1 (by norm_num [coeff, rate])
  have l2 := le_of_not_ge e1
  have h2 : Fit F b (K * √(b:ℝ)) 618475290624 10035992001894652837888 := (join add u36 u39)
  by_cases e2 : n ≤ 618475290624*b
  · exact price hk mono l2 e2 h2 (by norm_num [coeff, rate])
  have l3 := le_of_not_ge e2
  have h3 : Fit F b (K * √(b:ℝ)) 619549032448 10363672001894652837888 := (join add (join add u30 u36) u39)
  by_cases e3 : n ≤ 619549032448*b
  · exact price hk mono l3 e3 h3 (by norm_num [coeff, rate])
  have l4 := le_of_not_ge e3
  have h4 : Fit F b (K * √(b:ℝ)) 619683250176 10479524376924256788480 := (join add (join add (join add u27 u30) u36) u39)
  by_cases e4 : n ≤ 619683250176*b
  · exact price hk mono l4 e4 h4 (by norm_num [coeff, rate])
  have l5 := le_of_not_ge e4
  have h5 : Fit F b (K * √(b:ℝ)) 619683512320 10484644376924256788480 := (join add (join add (join add (join add u18 u27) u30) u36) u39)
  by_cases e5 : n ≤ 619683512320*b
  · exact price hk mono l5 e5 h5 (by norm_num [coeff, rate])
  have l6 := le_of_not_ge e5
  have h6 : Fit F b (K * √(b:ℝ)) 619683520512 10485549473604175569344 := (join add (join add (join add (join add (join add u13 u18) u27) u30) u36) u39)
  by_cases e6 : n ≤ 619683520512*b
  · exact price hk mono l6 e6 h6 (by norm_num [coeff, rate])
  have l7 := le_of_not_ge e6
  have h7 : Fit F b (K * √(b:ℝ)) 619683520768 10485709473604175569344 := (join add (join add (join add (join add (join add (join add u8 u13) u18) u27) u30) u36) u39)
  by_cases e7 : n ≤ 619683520768*b
  · exact price hk mono l7 e7 h7 (by norm_num [coeff, rate])
  have l8 := le_of_not_ge e7
  have h8 : Fit F b (K * √(b:ℝ)) 619683520784 10485749473604175569344 := (join add (join add (join add (join add (join add (join add (join add u4 u8) u13) u18) u27) u30) u36) u39)
  by_cases e8 : n ≤ 619683520784*b
  · exact price hk mono l8 e8 h8 (by norm_num [coeff, rate])
  have l9 := le_of_not_ge e8
  have h9 : Fit F b (K * √(b:ℝ)) 619683520785 10485759473604175569344 := (join add (join add (join add (join add (join add (join add (join add (join add u0 u4) u8) u13) u18) u27) u30) u36) u39)
  by_cases e9 : n ≤ 619683520785*b
  · exact price hk mono l9 e9 h9 (by norm_num [coeff, rate])
  have l10 := le_of_not_ge e9
  have h10 : Fit F b (K * √(b:ℝ)) 1099511627776 10485760000000000000000 := u40
  exact price hk mono l10 hu h10 (by norm_num [coeff, rate])

theorem all_larger {K : ℝ} (hk : 0 ≤ K) (hb : 0 < b)
    (mono : Monotone F) (add : ∀ m n, F (m+n) ≤ F m + F n)
    (h : ∀ j : ℕ, F (2^j*b) ≤ K * √((2^j*b:ℕ):ℝ))
    (n : ℕ) (hn : 549755813888*b ≤ n) :
    coeff * F n ≤ K * √(n:ℝ) := by
  have ex : ∃ j : ℕ, n ≤ 1099511627776*(2^j*b) := by
    refine ⟨n, ?_⟩
    have hn' : n < 2^n := Nat.lt_two_pow_self
    have hb' : 2^n ≤ 2^n*b := Nat.le_mul_of_pos_right _ hb
    omega
  let j := Nat.find ex
  have hi : n ≤ 1099511627776*(2^j*b) := Nat.find_spec ex
  have lo : 549755813888*(2^j*b) ≤ n := by
    cases e : j with
    | zero => simpa using hn
    | succ k =>
      have hlt : k < Nat.find ex := by change k < j; omega
      have he : ¬ n ≤ 1099511627776*(2^k*b) := Nat.find_min ex hlt
      rw [pow_succ, Nat.mul_assoc (2^k) 2 b, Nat.mul_left_comm (2^k) 2]
      omega
  apply octave hk mono add lo hi
  intro i _
  have hc := h (i+j)
  rw [pow_add, Nat.mul_assoc] at hc
  refine hc.trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^i)]
  ring

#print axioms all_larger
end SparseScale
end
end

/-! ## Sparse -/
section
noncomputable section
open Real
namespace AP3

def adjusted (n : ℕ) := loss n + Real.log 2

theorem adjusted_mono : Monotone adjusted := by
  intro a b hab
  unfold adjusted
  linarith [loss_mono hab]

theorem adjusted_sub (m n : ℕ) : adjusted (m+n) ≤ adjusted m + adjusted n := by
  unfold adjusted
  linarith [loss_add m n]

theorem sampled_bound {b : ℕ} {K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (h : ∀ j : ℕ, adjusted (2^j*b) ≤ K * √((2^j*b:ℕ):ℝ))
    (n : ℕ) (hn : 549755813888*b ≤ n) :
    SparseScale.coeff * adjusted n ≤ K * √(n:ℝ) :=
  SparseScale.all_larger hk hb adjusted_mono adjusted_sub h n hn

def upper (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → adjusted n ≤ (L+ε)*√(n:ℝ)

def sampled (b : ℕ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    adjusted (2^j*b) ≤ (L+ε)*√((2^j*b:ℕ):ℝ)

theorem to_sampled {b : ℕ} (hb : 0 < b) {L : ℝ} (h : upper L) : sampled b L := by
  intro ε he
  obtain ⟨M,hM⟩ := h ε he
  refine ⟨M, fun j hj => hM _ ?_⟩
  have hj' : j < 2^j := Nat.lt_two_pow_self
  exact hj.trans (hj'.le.trans (Nat.le_mul_of_pos_right _ hb))

theorem from_sampled {b : ℕ} (hb : 0 < b) {L : ℝ} (hl : 0 ≤ L)
    (h : sampled b L) : upper (L / SparseScale.coeff) := by
  intro ε he
  have hc : 0 < SparseScale.coeff := by unfold SparseScale.coeff; norm_num
  obtain ⟨J,hJ⟩ := h _ (mul_pos he hc)
  have H : ∀ i : ℕ, adjusted (2^i*(2^J*b)) ≤ (L+ε*SparseScale.coeff)*√((2^i*(2^J*b):ℕ):ℝ) := by
    intro i
    rw [← Nat.mul_assoc, ← pow_add]
    exact hJ _ (by omega)
  refine ⟨549755813888*(2^J*b), fun n hn => ?_⟩
  have u := sampled_bound (b := 2^J*b) (K := L+ε*SparseScale.coeff) (by positivity) (by positivity) H n hn
  apply (mul_le_mul_iff_right₀ hc).mp
  refine u.trans_eq ?_
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hc.ne', mul_comm SparseScale.coeff ε]

theorem sparse_zero_iff {b : ℕ} (hb : 0 < b) : sampled b 0 ↔ upper 0 := by
  refine ⟨fun h => ?_, to_sampled hb⟩
  simpa using from_sampled hb le_rfl h

#print axioms sampled_bound
#print axioms from_sampled
#print axioms sparse_zero_iff
end AP3
end
end

/-! ## Tail -/
section
/-!
Passing from logarithmic exponents to all interval lengths.
All divisions used to compare tails have positive denominators.
-/
noncomputable section
open Real Filter Topology

namespace AP3Tail

def ratio (N : ℕ) : ℝ :=
  Real.log ((N : ℝ) / (AP3.r3 N : ℝ)) / √(Real.log (N : ℝ) / Real.log 2)

def intervalUpper (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ratio N ≤ L + ε

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem ratio_pow (n : ℕ) :
    ratio (2^n) = AP3.loss n / √(n : ℝ) := by
  unfold ratio
  rw [AP3.loss_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ log_two_pos.ne']

theorem bracket {n N : ℕ} (hl : 2^n ≤ N) (hu : N < 2^(n+1)) :
    Real.log ((N : ℝ) / (AP3.r3 N : ℝ)) ≤ AP3.loss n + Real.log 2 ∧
    (n : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have pos : 0 < N := (show 0 < (2:ℕ)^n by positivity).trans_le hl
  have rp : 0 < (AP3.r3 N : ℝ) := Nat.cast_pos.mpr (AP3.r3_pos pos)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr pos
  have h₁ := Real.log_le_log hp (Nat.cast_le.mpr hu.le)
  have h₂ := Real.log_le_log (AP3.dyadic_real_pos n) (Nat.cast_le.mpr (AP3.r3_mono hl))
  have h₃ := Real.log_le_log (Nat.cast_pos.mpr (show 0 < (2:ℕ)^n by positivity) : 0 < ((2^n:ℕ):ℝ))
    (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one] at h₁
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h₃
  refine ⟨?_, (le_div_iff₀ log_two_pos).mpr h₃⟩
  rw [Real.log_div hp.ne' rp.ne']
  unfold AP3.loss
  linarith

theorem absorb {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → Real.log 2 ≤ ε * √(n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((Real.log 2 / ε) ^ 2)
  refine ⟨M, fun n hn => ?_⟩
  have h := Real.sqrt_le_sqrt (hM.trans (Nat.cast_le.mpr hn))
  rw [Real.sqrt_sq (div_nonneg log_two_pos.le he.le)] at h
  rw [mul_comm]
  exact (div_le_iff₀ he).mp h

theorem sequence_iff (a : ℕ → ℕ) (ha : ∀ j : ℕ, j ≤ a j) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      AP3.loss (a j) + Real.log 2 ≤ (L + ε) * √(a j : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ratio (2^(a j)) ≤ L + ε) := by
  constructor
  · intro h ε he
    obtain ⟨J, hJ⟩ := h ε he
    refine ⟨max 1 J, fun j hj => ?_⟩
    have hj' : 0 < a j := (le_max_left 1 J).trans (hj.trans (ha j))
    rw [ratio_pow, div_le_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hj'))]
    exact (le_add_of_nonneg_right log_two_pos.le).trans (hJ j ((le_max_right _ _).trans hj))
  · intro h ε he
    obtain ⟨J, hJ⟩ := h _ (half_pos he)
    obtain ⟨M, hM⟩ := absorb (half_pos he)
    refine ⟨max 1 (max J M), fun j hj => ?_⟩
    have hj' : 0 < a j := (le_max_left 1 _).trans (hj.trans (ha j))
    have hu := hJ j (by omega)
    rw [ratio_pow, div_le_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hj'))] at hu
    have hv := hM (a j) ((show M ≤ j by omega).trans (ha j))
    linarith

theorem shifted_iff {L : ℝ} (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
       AP3.loss n + Real.log 2 ≤ (L + ε) * √(n : ℝ)) ↔ intervalUpper L := by
  constructor
  · intro h ε he
    obtain ⟨M, hM⟩ := h ε he
    refine ⟨2^(max 1 M), fun N hN => ?_⟩
    let n := Nat.log 2 N
    have hn : max 1 M ≤ n := Nat.le_log_of_pow_le (by decide) hN
    have hpos : 0 < N := (show 0 < (2:ℕ)^(max 1 M) by positivity).trans_le hN
    obtain ⟨hl, hu⟩ := bracket (Nat.pow_log_le_self 2 hpos.ne')
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) N)
    have hn' : 0 < n := (le_max_left 1 M).trans hn
    have hden := Real.sqrt_pos_of_pos ((Nat.cast_pos.mpr hn' : 0 < (n:ℝ)).trans_le hu)
    unfold ratio
    apply (div_le_iff₀ hden).mpr
    exact hl.trans ((hM n ((le_max_right 1 M).trans hn)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (add_nonneg hL he.le)))
  · intro h
    apply (sequence_iff id (fun _ => le_rfl) L).mpr
    intro ε he
    obtain ⟨M, hM⟩ := h ε he
    refine ⟨M, fun j hj => hM _ (hj.trans ?_)⟩
    exact Nat.lt_two_pow_self.le

theorem sampled_iff {b : ℕ} (hb : 0 < b) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      AP3.loss (2^j*b) + Real.log 2 ≤ (L+ε)*√((2^j*b:ℕ):ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ratio (2^(2^j*b)) ≤ L + ε) := by
  apply sequence_iff (fun j => 2^j*b)
  exact fun j => Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb)

#print axioms bracket
#print axioms shifted_iff
#print axioms sampled_iff

theorem ratio_nonneg {N : ℕ} (h : 0 < N) : 0 ≤ ratio N := by
  have hr : 0 < (AP3.r3 N : ℝ) := Nat.cast_pos.mpr (AP3.r3_pos h)
  have hq : 1 ≤ (N : ℝ) / (AP3.r3 N : ℝ) :=
    (one_le_div hr).mpr (Nat.cast_le.mpr (AP3.r3_le N))
  exact div_nonneg (Real.log_nonneg hq) (Real.sqrt_nonneg _)

theorem ratio_zero_iff (u : ℕ → ℕ) (hu : ∀ n : ℕ, 0 < n → 0 < u n) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ratio (u n) ≤ 0 + ε) ↔
    Tendsto (fun n => ratio (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε he
    obtain ⟨M, hM⟩ := h _ (half_pos he)
    refine ⟨max 1 M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ratio_nonneg (hu n (by omega)))]
    linarith [hM n (by omega)]
  · intro h ε he
    obtain ⟨M, hM⟩ := h ε he
    refine ⟨M, fun n hn => ?_⟩
    have hv := hM n hn
    rw [Real.dist_eq, sub_zero] at hv
    rw [zero_add]
    exact (le_abs_self _).trans hv.le

theorem zero_iff : intervalUpper 0 ↔ Tendsto ratio atTop (𝓝 0) :=
  ratio_zero_iff id (fun _ h => h)

theorem sampled_zero_iff {b : ℕ} (hb : 0 < b) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      AP3.loss (2^j*b) + Real.log 2 ≤ (0+ε)*√((2^j*b:ℕ):ℝ)) ↔
    Tendsto (fun j : ℕ => ratio (2^(2^j*b))) atTop (𝓝 0) :=
  (sampled_iff hb 0).trans (ratio_zero_iff (fun j => 2^(2^j*b)) (fun _ _ => by positivity))

#print axioms zero_iff
#print axioms sampled_zero_iff
end AP3Tail
end
end

/-! ## Main -/
section
/-! Bounds on the actual interval extremal function. The statement at
zero uses ordinary limits, with no assumption about existence of a
leading coefficient. The quantitative result is stated using eventual
upper bounds so that boundedness need not be supplied from outside Lean. -/
open Filter Topology

namespace IntervalSampling
open AP3Tail

theorem quantitative {b : ℕ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ratio (2^(2^j*b)) ≤ L + ε) :
    intervalUpper (L / SparseScale.coeff) := by
  have hc : 0 < SparseScale.coeff := by unfold SparseScale.coeff; norm_num
  exact (shifted_iff (div_nonneg hL hc.le)).mp
    (AP3.from_sampled hb hL ((sampled_iff hb L).mpr h))

theorem restriction {b : ℕ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L)
    (h : intervalUpper L) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ratio (2^(2^j*b)) ≤ L + ε :=
  (sampled_iff hb L).mp (AP3.to_sampled hb ((shifted_iff hL).mpr h))

theorem zero_criterion {b : ℕ} (hb : 0 < b) :
    Tendsto (fun j : ℕ => ratio (2^(2^j*b))) atTop (𝓝 0) ↔
    Tendsto ratio atTop (𝓝 0) :=
  (sampled_zero_iff hb).symm.trans ((AP3.sparse_zero_iff hb).trans
    ((shifted_iff (L := 0) le_rfl).trans zero_iff))

#print axioms quantitative
#print axioms restriction
#print axioms zero_criterion
end IntervalSampling
end

/-! ## Limsup -/
section
/-!
Real limsup statements with explicit upper boundedness.
The limsup of an unbounded real sequence cannot be used as an extended-real bound.
-/
noncomputable section
open Filter

namespace AP3Tail

theorem seq_bounded {u : ℕ → ℝ} (h : BddAbove (Set.range u)) :
    IsBoundedUnder (· ≤ ·) atTop u := by
  obtain ⟨a, ha⟩ := h
  exact isBoundedUnder_of_eventually_le (a := a)
    (Eventually.of_forall (fun i => ha (Set.mem_range_self i)))

theorem seq_limsup_nonneg {u : ℕ → ℝ} (hu : ∀ i : ℕ, 0 < i → 0 ≤ u i)
    (h : BddAbove (Set.range u)) : 0 ≤ limsup u atTop := by
  apply le_limsup_of_le (seq_bounded h)
  intro a ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  exact (hu (N+1) (Nat.succ_pos _)).trans (hN _ (Nat.le_succ N))

theorem seq_upper_iff {u : ℕ → ℝ} (hu : ∀ i : ℕ, 0 < i → 0 ≤ u i)
    (h : BddAbove (Set.range u)) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → u n ≤ L + ε) ↔
      limsup u atTop ≤ L := by
  have h₀ : ∀ᶠ i : ℕ in atTop, 0 ≤ u i := eventually_atTop.mpr ⟨1, hu⟩
  rw [limsup_le_iff' (isCoboundedUnder_le_of_eventually_le atTop h₀) (seq_bounded h)]
  constructor
  · intro ht y hy
    have h' := ht (y-L) (sub_pos.mpr hy)
    rw [add_sub_cancel] at h'
    exact eventually_atTop.mpr h'
  · intro ht ε he
    exact eventually_atTop.mp (ht _ (lt_add_of_pos_right L he))

theorem ratio_limsup_nonneg (h : BddAbove (Set.range ratio)) :
    0 ≤ limsup ratio atTop :=
  seq_limsup_nonneg (fun _ hi => ratio_nonneg hi) h

theorem interval_limsup_iff (h : BddAbove (Set.range ratio)) (L : ℝ) :
    intervalUpper L ↔ limsup ratio atTop ≤ L :=
  seq_upper_iff (fun _ hi => ratio_nonneg hi) h L

def sampleRatio (b j : ℕ) : ℝ := ratio (2^(2^j*b))

theorem sample_bounded (h : BddAbove (Set.range ratio)) (b : ℕ) :
    BddAbove (Set.range (sampleRatio b)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ha ⟨2^(2^j*b), rfl⟩

theorem sampled_limsup_nonneg (h : BddAbove (Set.range ratio)) (b : ℕ) :
    0 ≤ limsup (sampleRatio b) atTop :=
  seq_limsup_nonneg (u := sampleRatio b) (fun _ _ => ratio_nonneg (by positivity))
    (sample_bounded h b)

theorem sampled_limsup_iff (h : BddAbove (Set.range ratio)) (b : ℕ) (L : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ratio (2^(2^j*b)) ≤ L + ε) ↔ limsup (sampleRatio b) atTop ≤ L :=
  seq_upper_iff (u := sampleRatio b) (fun _ _ => ratio_nonneg (by positivity))
    (sample_bounded h b) L

theorem sampled_limsup_le (h : BddAbove (Set.range ratio)) {b : ℕ} (hb : 0 < b) :
    limsup (sampleRatio b) atTop ≤ limsup ratio atTop := by
  apply (sampled_limsup_iff h b _).mp
  intro ε he
  obtain ⟨M, hM⟩ := (interval_limsup_iff h _).mpr le_rfl ε he
  refine ⟨M, fun j hj => hM _ ?_⟩
  have h₁ : j ≤ 2^j*b := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb)
  exact (hj.trans h₁).trans Nat.lt_two_pow_self.le

#print axioms seq_limsup_nonneg
#print axioms seq_upper_iff
#print axioms ratio_limsup_nonneg
#print axioms interval_limsup_iff
#print axioms sampled_limsup_nonneg
#print axioms sampled_limsup_iff
#print axioms sampled_limsup_le
end AP3Tail
end
end

/-! ## Behrend -/
section
/-!
The extremal function from Product agrees with Mathlib's Roth number.
Behrend's explicit lower bound gives an unconditional bound on the
normalized logarithmic deficit. We handle both initial indices separately.
-/

noncomputable section
open Real
namespace AP3Tail

theorem free_iff_threeAPFree (s : Finset ℕ) :
    AP3.Free s ↔ ThreeAPFree (s : Set ℕ) := by
  rw [threeAPFree_iff_eq_right]
  constructor
  · intro h x hx y hy z hz he
    exact h x hx y hy z hz (by rw [two_mul]; exact he)
  · intro h x hx y hy z hz he
    exact h hx hy hz (by rw [← two_mul]; exact he)

theorem r3_eq_roth (N : ℕ) : AP3.r3 N = rothNumberNat N := by
  apply le_antisymm
  · obtain ⟨s, hs, hf, hc⟩ := AP3.extremizer N
    exact ThreeAPFree.le_rothNumberNat s ((free_iff_threeAPFree s).mp hf)
      (fun _ hx => Finset.mem_range.mp (hs hx)) hc
  · obtain ⟨s, hs, hc, hf⟩ := rothNumberNat_spec N
    rw [← hc]
    exact AP3.card_le hs ((free_iff_threeAPFree s).mpr hf)

theorem ratio_behrend (N : ℕ) : ratio N ≤ 4 * √(Real.log 2) := by
  have h₂ : 0 < √(Real.log 2) := Real.sqrt_pos_of_pos log_two_pos
  by_cases h : 1 < N
  · have hN : 1 < (N : ℝ) := Nat.one_lt_cast.mpr h
    have hn : 0 < (N : ℝ) := zero_lt_one.trans hN
    have hr :
        0 < (AP3.r3 N : ℝ) := Nat.cast_pos.mpr (AP3.r3_pos (by omega))
    have hB : (N : ℝ) * Real.exp (-4 * √(Real.log (N : ℝ))) ≤ (AP3.r3 N : ℝ) := by
      rw [r3_eq_roth]
      exact Behrend.roth_lower_bound (N := N)
    have hu := Real.log_le_log (mul_pos hn (Real.exp_pos _)) hB
    rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hu
    have hlog := Real.log_pos hN
    unfold ratio
    rw [Real.log_div hn.ne' hr.ne', Real.sqrt_div hlog.le,
      div_le_iff₀ (div_pos (Real.sqrt_pos_of_pos hlog) h₂),
      mul_assoc, mul_div_cancel₀ _ h₂.ne']
    linarith
  · have h₀ : N = 0 ∨ N = 1 := by omega
    rcases h₀ with rfl | rfl <;> simp [ratio]

theorem ratio_bounded : BddAbove (Set.range ratio) := by
  refine ⟨4 * √(Real.log 2), ?_⟩
  rintro _ ⟨N, rfl⟩
  exact ratio_behrend N

#print axioms free_iff_threeAPFree
#print axioms r3_eq_roth
#print axioms ratio_behrend
#print axioms ratio_bounded
end AP3Tail
end
end

/-! ## Cost -/
section
/-! Exact norm and cover inequalities for a greedy binary prefix. -/
noncomputable section
open Real
namespace AttackCost

/-- The dyadic weight w has conjugate e. The two residuals, divided by their
respective weights, are conjugate elements of the quadratic integer ring. -/
def Grid (w e S C : ℝ) : Prop :=
  (e = w ∨ e = -w) ∧ ∃ a b : ℤ,
    1-S = w*((a:ℝ) + b*√2) ∧ 1-C = e*((a:ℝ) - b*√2)

theorem grid_zero : Grid 1 1 0 0 := by
  refine ⟨Or.inl rfl, 1, 0, ?_, ?_⟩ <;> norm_num

/-- Read another digit d. Both 0 and 1 are allowed, even signed coefficients
are harmless. The weight e changes sign at each step. -/
theorem grid_step {w e S C : ℝ} (h : Grid w e S C) (d : ℤ) :
    Grid (w/√2) (-e/√2) (S+d*(w/√2)) (C+d*(-e/√2)) := by
  obtain ⟨he, a, b, ha, hb⟩ := h
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have rt : (0:ℝ) < √2 := by positivity
  refine ⟨?_, 2*b-d, a, ?_, ?_⟩
  · rcases he with rfl | rfl
    · right; rw [neg_div]
    · left; rw [neg_neg]
  · rw [← sub_sub, ha]
    push_cast
    field_simp
    linear_combination w * (b:ℝ) * sq
  · rw [← sub_sub, hb]
    push_cast
    field_simp
    linear_combination -e * (b:ℝ) * sq

/-- If both residuals are positive, their product is at least w².
The proof uses the integrality of the norm, so no bound on rounding error
or irrationality theorem is required. -/
theorem norm_product {w e S C : ℝ} (h : Grid w e S C)
    (hs : S < 1) (hc : C < 1) : w^2 ≤ (1-S)*(1-C) := by
  obtain ⟨he,a,b,ha,hb⟩ := h
  have prod : ∃ z : ℤ, (1-S)*(1-C) = (z:ℝ)*w^2 := by
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [ha,hb]
    rcases he with h | h
    · refine ⟨a^2-2*b^2, ?_⟩
      rw [h]
      push_cast
      linear_combination -(w^2 * (b:ℝ)^2) * sq
    · refine ⟨2*b^2-a^2, ?_⟩
      rw [h]
      push_cast
      linear_combination (w^2 * (b:ℝ)^2) * sq
  obtain ⟨z, hz⟩ := prod
  have pos : 0 < (1-S)*(1-C) := mul_pos (sub_pos.mpr hs) (sub_pos.mpr hc)
  rw [hz] at pos ⊢
  have hreal : 0 < (z:ℝ) := by
    by_contra! hn
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg w))) pos
  have hpos : 0 < z := by exact_mod_cast hreal
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  exact le_mul_of_one_le_left (sq_nonneg w) h1

/-- S=P+Q, C=P-Q for the even and odd weight totals P, Q.
The bit in place four supplies P ≥ 1/4. -/
theorem residual {w e P Q : ℝ} (h : Grid w e (P+Q) (P-Q))
    (hs : P+Q < 1) (hp : 1/4 ≤ P) (hq : 0 ≤ Q) :
    2/3*w^2 ≤ 1-(P+Q) := by
  have h₁ := norm_product h hs (by linarith)
  have h₂ : 1-(P-Q) ≤ 3/2 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs.le)
  linarith

/-- A half-sized last coin suffices up to the midpoint. The full last coin
suffices beyond it. The two inequalities clear the squared costs exactly. -/
theorem halves (s w V T : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hw4 : w ≤ 1/4)
    (hT : 9/16 ≤ T) (hV : T ≤ V + 8/7*w^2) (hS : 19/20 ≤ s+w)
    (hnorm : 2/3*w^2 ≤ 1-s-w) :
    (s+w/Real.sqrt 2)^2*T ≤ V ∧ (s+w)^2*T ≤ V+w^2/2 := by
  have rt : (0:ℝ) < √2 := by positivity
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have rlo : (7:ℝ)/5 ≤ √2 := by nlinarith
  have rhi : √(2:ℝ) ≤ 3/2 := by nlinarith
  have lw : 2/3*w ≤ w/√2 := by
    apply (le_div_iff₀ rt).mpr
    nlinarith [mul_le_mul_of_nonneg_left rhi hw.le]
  have uw : w/√2 ≤ 5/7*w := by
    apply (div_le_iff₀ rt).mpr
    nlinarith [mul_le_mul_of_nonneg_left rlo hw.le]
  have ht : 0 ≤ T := by linarith
  constructor
  · let x := s+w/√2
    have h0 : 0 ≤ x := by unfold x; positivity
    have a : 2/7*w ≤ 1-x := by unfold x; nlinarith [sq_nonneg w]
    have b : 11/6 ≤ 1+x := by unfold x; linarith
    have c := mul_le_mul a b (by norm_num) (by linarith)
    have d := mul_le_mul c hT (by norm_num) (by nlinarith)
    change x^2*T ≤ V
    nlinarith [mul_le_mul_of_nonneg_left hw4 hw.le]
  · have a : 2/3*w^2 ≤ 1-(s+w) := by linarith
    have b : 39/20 ≤ 1+(s+w) := by linarith
    have c := mul_le_mul a b (by norm_num) (by nlinarith)
    have d := mul_le_mul c hT (by norm_num) (by nlinarith)
    nlinarith [sq_nonneg w]

#print axioms grid_zero
#print axioms grid_step
#print axioms norm_product
#print axioms residual
#print axioms halves
end AttackCost
end
end

/-! ## Greedy -/
section
/-! Strict greedy binary expansion under a unit square-root budget. -/
noncomputable section
open Real
namespace DyadicGreedy

def weight : ℕ → ℝ
  | 0 => 1
  | n+1 => weight n / √2

def cost : ℕ → ℝ
  | 0 => 0
  | n+1 => if cost n + weight (n+1) < 1 then cost n + weight (n+1) else cost n

/-- Zero-indexed decision at position n+1. -/
def takeBit (n : ℕ) : Prop := cost n + weight (n+1) < 1

theorem weight_pos (n : ℕ) : 0 < weight n := by
  induction n with
  | zero => norm_num [weight]
  | succ n ih => rw [weight]; positivity

theorem weight_step (n : ℕ) : weight n = weight (n+1) * √2 := by
  change weight n = weight n / √2 * √2
  rw [ div_mul_cancel₀ _ (by positivity : √(2:ℝ) ≠ 0)]

theorem weight_sq (n : ℕ) : (weight n)^2 = 2 * (weight (n+1))^2 := by
  calc
    _ = (weight (n+1) * √2)^2 := congrArg (fun x : ℝ => x^2) (weight_step n)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]

theorem weight_down (n : ℕ) : weight (n+1) ≤ weight n := by
  have h : (1:ℝ) ≤ √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact (le_mul_of_one_le_right (weight_pos (n+1)).le h).trans_eq (weight_step n).symm

theorem weight_two (n : ℕ) : weight n = 2 * weight (n+2) := by
  calc
    _ = weight (n+1) * √2 := weight_step n
    _ = weight (n+2) * √2 * √2 := congrArg (fun x : ℝ => x * √2) (weight_step (n+1))
    _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]

theorem weight_bound (n : ℕ) : weight n ≤ 3/2 * weight (n+1) := by
  have h : √(2:ℝ) ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = weight (n+1) * √2 := weight_step n
    _ ≤ weight (n+1) * (3/2) := mul_le_mul_of_nonneg_left h (weight_pos _).le
    _ = _ := mul_comm _ _

theorem residual (n : ℕ) : 0 < 1-cost n ∧ 1-cost n ≤ weight n := by
  induction n with
  | zero => norm_num [weight, cost]
  | succ n ih =>
    rw [cost]
    split
    · constructor <;> linarith [weight_bound n, weight_pos (n+1)]
    · constructor <;> linarith

theorem spacing (n : ℕ) (h : takeBit n) : ¬takeBit (n+1) ∧ ¬takeBit (n+2) := by
  unfold takeBit at *
  have hc : cost (n+1) = cost n + weight (n+1) := by rw [cost]; simp only [h, ↓reduceIte]
  have hs : 1-cost (n+1) ≤ weight (n+3) := by
    linarith [(residual n).2, weight_bound n, weight_two (n+1)]
  have h1 : ¬ cost (n+1) + weight (n+2) < 1 := by linarith [weight_down (n+2)]
  refine ⟨h1, ?_⟩
  have hc' : cost (n+2) = cost (n+1) := by rw [cost]; simp only [h1, ↓reduceIte]
  linarith

def capacity : ℕ → ℝ
  | 0 => 0
  | n+1 => if cost n + weight (n+1) < 1 then capacity n + (weight (n+1))^2 else capacity n

/-- All binary words of length n with total cost s and total length v.
The first position has cost 1/√2 and length 1/2. -/
inductive Word : ℕ → ℝ → ℝ → Prop
  | empty : Word 0 0 0
  | skip {n s v} : Word n s v → Word (n+1) s v
  | add {n s v} : Word n s v → Word (n+1) (s + weight (n+1)) (v + (weight (n+1))^2)

theorem feasible (n : ℕ) : Word n (cost n) (capacity n) ∧ cost n < 1 := by
  refine ⟨?_, by linarith [(residual n).1]⟩
  induction n with
  | zero => exact Word.empty
  | succ n ih =>
    rw [cost, capacity]
    split
    · exact Word.add ih
    · exact Word.skip ih

theorem capacity_step (n : ℕ) : capacity n ≤ capacity (n+1) := by
  rw [capacity]
  split <;> linarith [sq_nonneg (weight (n+1))]

/-- A budget-feasible competitor is identical in both totals or trails by
at least one unit in the last binary place. -/
theorem optimal_gap {n : ℕ} {s v : ℝ} (word : Word n s v) (hs : s < 1) :
    (s = cost n ∧ v = capacity n) ∨ v + (weight n)^2 ≤ capacity n := by
  induction word with
  | empty => exact Or.inl ⟨rfl, rfl⟩
  | @skip n s v _ ih =>
    rcases ih hs with ⟨rfl, rfl⟩ | gap
    · rw [cost, capacity]
      split
      · exact Or.inr le_rfl
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (by linarith [weight_sq n, sq_nonneg (weight (n+1)), capacity_step n])
  | @add n s v _ ih =>
    rcases ih (by linarith [weight_pos (n+1)]) with ⟨rfl, rfl⟩ | gap
    · left
      rw [cost, capacity]
      simp only [hs, ↓reduceIte, and_self]
    · exact Or.inr (by linarith [weight_sq n, capacity_step n])

theorem optimal {n : ℕ} {s v : ℝ} (word : Word n s v) (hs : s < 1) :
    v ≤ capacity n := by
  rcases optimal_gap word hs with h | h
  · exact h.2.le
  · linarith [sq_nonneg (weight n)]

#print axioms feasible
#print axioms optimal
#print axioms residual
#print axioms spacing
end DyadicGreedy
end
end

/-! ## GreedyCover -/
section
/-! The exact prefix tail estimate. -/
noncomputable section
open Real
namespace DyadicGreedy

theorem capacity_mono : Monotone capacity := monotone_nat_of_le_succ capacity_step

theorem cap_skip {n : ℕ} (h : ¬takeBit n) : capacity (n+1) = capacity n := by
  unfold takeBit at h
  rw [capacity]
  simp only [h, ↓reduceIte]

theorem cap_take {n : ℕ} (h : takeBit n) :
    capacity (n+1) = capacity n + (weight (n+1))^2 := by
  unfold takeBit at h
  rw [capacity]
  simp only [h, ↓reduceIte]

theorem cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cost]
  split <;> linarith [weight_pos (n+1)]

theorem weight_anti : Antitone weight := antitone_nat_of_succ_le weight_down

theorem tail (k n : ℕ) :
    capacity (n+k) ≤ capacity n + 8/7 * (weight (n+1))^2 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      simp only [Nat.add_zero]
      linarith [sq_nonneg (weight (n+1))]
    by_cases ht : takeBit n
    · obtain ⟨h1,h2⟩ := spacing n ht
      have eq : capacity (n+3) = capacity n + (weight (n+1))^2 := by
        rw [cap_skip h2, cap_skip h1, cap_take ht]
      have h : capacity (n+k) ≤ capacity (n+3 + (k-3)) := capacity_mono (by omega)
      have u := ih (k-3) (by omega) (n+3)
      rw [eq] at u
      have e : (weight (n+1))^2 = 8 * (weight (n+4))^2 := by
        linarith [weight_sq (n+1), weight_sq (n+2), weight_sq (n+3)]
      linarith
    · have h := ih (k-1) (by omega) (n+1)
      rw [show n+1+(k-1) = n+k by omega, cap_skip ht] at h
      linarith [weight_sq (n+1), sq_nonneg (weight (n+2))]

theorem cap_bound (m n : ℕ) :
    capacity m ≤ capacity n + 8/7 * (weight (n+1))^2 :=
  (capacity_mono (show m ≤ n + (m-n) by omega)).trans (tail (m-n) n)

theorem one_bounds : 7/10 ≤ weight 1 ∧ weight 1 < 3/4 := by
  have h : (1:ℝ) = 2 * (weight 1)^2 := by simp [weight]
  have := weight_pos 1
  constructor <;> nlinarith

theorem start :
    cost 4 = weight 1 + 1/4 ∧ capacity 4 = 9/16 ∧ weight 4 = 1/4 := by
  have h : takeBit 0 := by
    change cost 0 + weight 1 < 1
    rw [cost]
    linarith [one_bounds.2]
  obtain ⟨h1,h2⟩ := spacing 0 h
  have hw2 : weight 2 = 1/2 := by
    have t : weight 0 = 2 * weight 2 := weight_two 0
    rw [weight] at t
    linarith
  have hw4 : weight 4 = 1/4 := by linarith [weight_two 2]
  have hc3 : cost 3 = weight 1 := by
    unfold takeBit at h h1 h2
    rw [cost]
    simp only [h2, ↓reduceIte]
    rw [cost]
    simp only [h1, ↓reduceIte]
    rw [cost]
    simp only [h, ↓reduceIte]
    rw [cost, zero_add]
  have h3 : takeBit 3 := by
    unfold takeBit
    linarith [one_bounds.2]
  refine ⟨?_, ?_, hw4⟩
  · unfold takeBit at h3
    rw [cost]
    simp only [h3, ↓reduceIte]
    rw [hc3, hw4]
  · have t : (weight 1)^2 = 2 * (weight 2)^2 := weight_sq 1
    rw [cap_take h3, cap_skip h2, cap_skip h1, cap_take h]
    rw [hw2] at t
    rw [t, hw4, capacity]
    norm_num

theorem grid_start : AttackCost.Grid (weight 4) (weight 4) (cost 4) (1/4 - weight 1) := by
  rw [start.1, start.2.2]
  have hw : weight 1 = √2 / 2 := by
    have h : (1:ℝ) = weight 1 * √2 := by
      change weight 0 = weight 1 * √2
      exact weight_step 0
    have t := congrArg (fun a : ℝ => a * √2) h
    have t' : 1 * √2 = weight 1 * √2 * √2 := t
    rw [mul_assoc, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at t'
    linarith
  refine ⟨Or.inl rfl, 3, -2, ?_, ?_⟩ <;> rw [hw] <;> push_cast <;> ring

theorem grid (n : ℕ) (hn : 4 ≤ n) :
    ∃ e C, AttackCost.Grid (weight n) e (cost n) C ∧
      1/2 ≤ cost n + C ∧ C ≤ cost n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨weight 4, 1/4 - weight 1, grid_start, ?_, ?_⟩ <;>
      linarith [start.1, one_bounds.1]
  | succ n hn ih =>
    obtain ⟨e,C,hg,hlo,hup⟩ := ih
    have hw : -weight (n+1) ≤ -e/√2 ∧ -e/√2 ≤ weight (n+1) := by
      have h := weight_pos (n+1)
      rcases hg.1 with he | he
      · rw [he, neg_div]
        change -weight (n+1) ≤ -weight (n+1) ∧ -weight (n+1) ≤ weight (n+1)
        constructor <;> linarith
      · rw [he, neg_neg]
        change -weight (n+1) ≤ weight (n+1) ∧ weight (n+1) ≤ weight (n+1)
        constructor <;> linarith
    rw [cost]
    split
    · refine ⟨-e/√2, C + (-e/√2), ?_, by linarith [hw.1], by linarith [hw.2]⟩
      simpa only [Int.cast_one, one_mul, weight] using AttackCost.grid_step hg 1
    · refine ⟨-e/√2, C, ?_, hlo, hup⟩
      simpa only [Int.cast_zero, zero_mul, add_zero, weight] using AttackCost.grid_step hg 0

theorem cost_gap (n : ℕ) (hn : 4 ≤ n) : 2/3 * (weight n)^2 ≤ 1 - cost n := by
  obtain ⟨e,C,hg,hlo,hup⟩ := grid n hn
  have hs : cost n < 1 := (feasible n).2
  have t := AttackCost.norm_product hg hs (hup.trans_lt hs)
  have h := mul_le_mul_of_nonneg_left (show 1-C ≤ 3/2 by linarith) (sub_nonneg.mpr hs.le)
  linarith

theorem local_cover {m n : ℕ} {x : ℝ} (hm : 4 ≤ m) (hn : 3 ≤ n)
    (hl : capacity n < x) (hu : x ≤ capacity (n+1)) :
    ∃ d ≤ n+2, ∃ s v, Word d s v ∧ x ≤ v ∧ s^2 * capacity m ≤ x := by
  have ht : takeBit n := by
    by_contra h
    linarith [cap_skip h]
  have hcn : cost (n+1) = cost n + weight (n+1) := by
    unfold takeBit at ht
    rw [cost]
    simp only [ht, ↓reduceIte]
  have hc : 0 ≤ cost n := by
    have t := cost_mono (Nat.zero_le n)
    rwa [cost] at t
  have hn' : 4 ≤ n+1 := by omega
  have hw : weight (n+1) ≤ 1/4 := (weight_anti hn').trans_eq start.2.2
  have hd : 9/16 ≤ capacity m := start.2.1.symm.le.trans (capacity_mono hm)
  have hs : 19/20 ≤ cost n + weight (n+1) := by
    linarith [cost_mono hn', start.1, one_bounds.1]
  have hg : 2/3 * (weight (n+1))^2 ≤ 1 - cost n - weight (n+1) := by
    linarith [cost_gap (n+1) hn']
  obtain ⟨a,b⟩ := AttackCost.halves _ _ _ _ hc (weight_pos (n+1)) hw hd (cap_bound m n) hs hg
  by_cases half : x ≤ capacity n + (weight (n+1))^2 / 2
  · refine ⟨n+2, le_rfl, _, _, Word.add (Word.skip (feasible n).1), ?_, ?_⟩
    · linarith [weight_sq (n+1)]
    · exact a.trans hl.le
  · refine ⟨n+1, by omega, _, _, (feasible (n+1)).1, hu, ?_⟩
    rw [hcn]
    exact b.trans (le_of_not_ge half)

theorem cap_three : capacity 3 = 1/2 := by
  have h : takeBit 0 := by
    change cost 0 + weight 1 < 1
    rw [cost]
    linarith [one_bounds.2]
  obtain ⟨h1,h2⟩ := spacing 0 h
  rw [cap_skip h2, cap_skip h1, cap_take h]
  have t : (1:ℝ) = 2 * (weight 1)^2 := by simp [weight]
  rw [capacity]
  linarith

/-- Any normalized target in (1/2, 1] admits either the unit coin or a
binary word through position m+1 at squared cost at most x / capacity m. -/
theorem cover (m : ℕ) (x : ℝ) (hm : 4 ≤ m) (hx : 1/2 < x) (hx' : x ≤ 1) :
    (x ≤ 1 ∧ 1^2 * capacity m ≤ x) ∨
    ∃ d ≤ m+1, ∃ s v, Word d s v ∧ x ≤ v ∧ s^2 * capacity m ≤ x := by
  by_cases hu : x ≤ capacity m
  · right
    have hex : ∃ i : ℕ, x ≤ capacity i := ⟨m, hu⟩
    have hs := Nat.find_spec hex
    have hmin := Nat.find_min' hex hu
    have hn : 3 < Nat.find hex := by
      by_contra! h
      linarith [capacity_mono h, cap_three]
    cases e : Nat.find hex with
    | zero => omega
    | succ n =>
      have hl : capacity n < x := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
      rw [e] at hs
      obtain ⟨d,hd,r⟩ := local_cover hm (by omega) hl hs
      exact ⟨d, by omega, r⟩
  · left
    exact ⟨hx', by simpa only [one_pow, one_mul] using (le_of_not_ge hu)⟩

#print axioms cover
#print axioms cost_gap
#print axioms cap_bound
end DyadicGreedy
end
end

/-! ## Capacity -/
section
/-! The limiting capacity of the strict greedy expansion. -/
noncomputable section
open Real
namespace DyadicGreedy

def T : ℝ := ⨆ n : ℕ, capacity n

theorem weight_sq_exact (n : ℕ) : (weight n)^2 = (1/2:ℝ)^n := by
  induction n with
  | zero => norm_num [weight]
  | succ n ih =>
    rw [pow_succ (1/2:ℝ) n]
    linarith [weight_sq n]

theorem word_bounds {n : ℕ} {s v : ℝ} (w : Word n s v) :
    0 ≤ s ∧ 0 ≤ v ∧ v + (weight n)^2 ≤ 1 := by
  induction w with
  | empty => norm_num [weight]
  | @skip n s v _ ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    linarith [ih.2.2, weight_sq n, sq_nonneg (weight (n+1))]
  | @add n s v _ ih =>
    refine ⟨add_nonneg ih.1 (weight_pos _).le, add_nonneg ih.2.1 (sq_nonneg _),?_⟩
    linarith [ih.2.2, weight_sq n]

theorem cap_nonneg (n : ℕ) : 0 ≤ capacity n := (word_bounds (feasible n).1).2.1

theorem cap_le_one (n : ℕ) : capacity n ≤ 1 := by
  linarith [(word_bounds (feasible n).1).2.2, sq_nonneg (weight n)]

theorem cap_lower {n : ℕ} (hn : 4 ≤ n) : 9/16 ≤ capacity n :=
  start.2.1.symm.le.trans (capacity_mono hn)

theorem cap_le_T (n : ℕ) : capacity n ≤ T :=
  le_ciSup (show BddAbove (Set.range capacity) from ⟨1, by
    rintro _ ⟨i,rfl⟩
    exact cap_le_one i⟩) n

theorem T_le {x : ℝ} (h : ∀ n, capacity n ≤ x) : T ≤ x :=
  ciSup_le h

theorem T_lower : 9/16 ≤ T := start.2.1.symm.le.trans (cap_le_T 4)

theorem T_pos : 0 < T := lt_of_lt_of_le (by norm_num) T_lower

theorem T_le_one : T ≤ 1 := T_le cap_le_one

theorem T_prefix (n : ℕ) :
    capacity n ≤ T ∧ T ≤ capacity n + 8/7 * (1/2:ℝ)^(n+1) := by
  refine ⟨cap_le_T n, T_le (fun m => ?_)⟩
  rw [← weight_sq_exact]
  exact cap_bound m n

theorem T_upper : T ≤ 67/112 := by
  have h := (T_prefix 4).2
  rw [start.2.1] at h
  norm_num at h
  linarith

/-- T is the least upper bound of all lengths achievable below unit
cost by finite distinct binary digits. -/
theorem T_characterization {x : ℝ} : T ≤ x ↔
    ∀ (n : ℕ) (s v : ℝ), Word n s v → s < 1 → v ≤ x := by
  constructor
  · intro h n s v w hs
    exact (optimal w hs).trans ((cap_le_T n).trans h)
  · intro h
    exact T_le fun n => h n _ _ (feasible n).1 (feasible n).2

#print axioms cap_le_T
#print axioms T_le
#print axioms T_prefix
#print axioms T_characterization
end DyadicGreedy
end
end

/-! ## Carry -/
section
/-! Repeated dyadic coins can be replaced by a distinct binary word
without increasing cost or changing total length. -/
noncomputable section
open Real
namespace DyadicGreedy

/-- A finite family of dyadic lengths, allowing repetitions.
Under a strict unit budget no length greater than or equal to one
can occur, so nonnegative indices include every admissible coin. -/
inductive Coins : ℝ → ℝ → Prop
  | empty : Coins 0 0
  | inc (j : ℕ) {s v} : Coins s v → Coins (s + weight j) (v + (weight j)^2)

theorem Word.coins {n : ℕ} {s v : ℝ} (w : Word n s v) : Coins s v := by
  induction w with
  | empty => exact Coins.empty
  | skip _ ih => exact ih
  | add _ ih => exact Coins.inc _ ih

theorem Word.pad {n m : ℕ} {s v : ℝ} (w : Word n s v) (h : n ≤ m) : Word m s v := by
  induction m, h using Nat.le_induction with
  | base => exact w
  | succ _ _ ih => exact Word.skip ih

/-- A carry replaces two equal lengths by one twice as large. At
position zero the strict budget rules out the carry. -/
theorem insert_last {n : ℕ} {s v : ℝ} (w : Word n s v) (h : s + weight n < 1) :
    ∃ t, Word n t (v + (weight n)^2) ∧ t ≤ s + weight n := by
  induction w with
  | empty => norm_num [weight] at h
  | skip w _ => exact ⟨_, Word.add w, le_rfl⟩
  | @add n s v w ih =>
    have hp : s + weight n < 1 := by linarith [weight_bound n, weight_pos (n+1)]
    obtain ⟨t,wt,ht⟩ := ih hp
    refine ⟨t, ?_, by linarith [weight_bound n, weight_pos (n+1)]⟩
    rw [show v + (weight (n+1))^2 + (weight (n+1))^2 = v + (weight n)^2 by
      linarith [weight_sq n]]
    exact Word.skip wt

theorem insert_bit {n : ℕ} {s v : ℝ} (w : Word n s v) (j : ℕ) (hj : j ≤ n)
    (h : s + weight j < 1) :
    ∃ t, Word n t (v + (weight j)^2) ∧ t ≤ s + weight j := by
  induction w with
  | empty =>
    have e : j = 0 := by omega
    exact e.symm ▸ insert_last Word.empty (by rwa [e] at h)
  | @skip n s v w ih =>
    by_cases e : j = n+1
    · subst j
      exact insert_last (Word.skip w) h
    obtain ⟨t,wt,ht⟩ := ih (by omega) h
    exact ⟨t, Word.skip wt, ht⟩
  | @add n s v w ih =>
    by_cases e : j = n+1
    · subst j
      exact insert_last (Word.add w) h
    obtain ⟨t,wt,ht⟩ := ih (by omega) (by linarith [weight_pos (n+1)])
    refine ⟨t + weight (n+1), ?_, by linarith⟩
    rw [add_right_comm v]
    exact Word.add wt

theorem Coins.compress {s v : ℝ} (c : Coins s v) (h : s < 1) :
    ∃ (n : ℕ) (t : ℝ), Word n t v ∧ t ≤ s := by
  induction c with
  | empty => exact ⟨0, 0, Word.empty, le_rfl⟩
  | @inc j s v _ ih =>
    obtain ⟨n,t,w,ht⟩ := ih (by linarith [weight_pos j])
    obtain ⟨u,z,hu⟩ := insert_bit (w.pad (le_max_left n j)) j (le_max_right n j) (by linarith)
    exact ⟨max n j, u, z, by linarith⟩

theorem Coins.bound {s v : ℝ} (c : Coins s v) (h : s < 1) : v ≤ T := by
  obtain ⟨n,t,w,ht⟩ := c.compress h
  exact T_characterization.mp le_rfl n t v w (ht.trans_lt h)

theorem T_coins {x : ℝ} : T ≤ x ↔ ∀ (s v : ℝ), Coins s v → s < 1 → v ≤ x := by
  constructor
  · exact fun h _ _ c hs => (c.bound hs).trans h
  · intro h
    exact T_characterization.mpr (fun _ _ _ w hs => h _ _ w.coins hs)

#print axioms Coins.compress
#print axioms T_coins
end DyadicGreedy
end
end

/-! ## Sharp -/
section
noncomputable section
open Real DyadicGreedy
namespace Sharp

theorem coin {b j i : ℕ} (hi : i ≤ j) :
    ((2^(j-i)*b : ℕ) : ℝ) = (weight i)^2 * ((2^j*b : ℕ) : ℝ) := by
  have h : (weight i)^2 * (2:ℝ)^i = 1 := by
    induction i with
    | zero => simp [weight]
    | succ i ih =>
      specialize ih (by omega)
      rw [weight_sq i] at ih
      rw [pow_succ (2:ℝ) i]
      linarith
  have e : (2:ℝ)^j = 2^i * 2^(j-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  push_cast
  rw [e, ← mul_assoc, ← mul_assoc, h, one_mul]

variable {F : ℕ → ℝ} {K : ℝ} {b : ℕ}

theorem scale_word (hK : 0 ≤ K)
    (add : ∀ a b, F (a+b) ≤ F a + F b)
    (sample : ∀ i : ℕ, F (2^i*b) ≤ K*√((2^i*b:ℕ):ℝ))
    {j d : ℕ} {s v : ℝ} (hw : Word d s v) (hd : d ≤ j) :
    0 ≤ s ∧ ∃ t : ℕ, (t:ℝ) = v * ((2^j*b:ℕ):ℝ) ∧
      (0 < t → F t ≤ s * (K*√((2^j*b:ℕ):ℝ))) := by
  induction hw with
  | empty => exact ⟨le_rfl, 0, by simp, by simp⟩
  | skip _ ih => exact ih (by omega)
  | @add n s v _ ih =>
    obtain ⟨hs,t,ht,ht'⟩ := ih (by omega)
    let u := 2^(j-(n+1))*b
    have he : (u:ℝ) = (weight (n+1))^2 * ((2^j*b:ℕ):ℝ) := coin hd
    have hp : F u ≤ weight (n+1) * (K*√((2^j*b:ℕ):ℝ)) := by
      refine (sample (j-(n+1))).trans_eq ?_
      change K * √(u:ℝ) = _
      rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (weight_pos _).le]
      ring
    refine ⟨add_nonneg hs (weight_pos _).le, t+u, ?_, ?_⟩
    · rw [Nat.cast_add, ht, he, add_mul]
    · intro _
      rw [add_mul]
      by_cases ht0 : t = 0
      · rw [ht0, zero_add]
        exact hp.trans (le_add_of_nonneg_left (by positivity))
      · exact (add t u).trans (add_le_add (ht' (by omega)) hp)

theorem cover_bound (hb : 0 < b) (hK : 0 ≤ K)
    (mono : Monotone F) (add : ∀ a b, F (a+b) ≤ F a + F b)
    (sample : ∀ i : ℕ, F (2^i*b) ≤ K*√((2^i*b:ℕ):ℝ))
    {m n j : ℕ} (hm : 4 ≤ m) (hj : m+1 ≤ j)
    (hl : 2^j*b < 2*n) (hu : n ≤ 2^j*b) :
    √(capacity m) * F n ≤ K * √(n:ℝ) := by
  let B := ((2^j*b:ℕ):ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hlo : 1/2 < (n:ℝ)/B := by
    apply (lt_div_iff₀ hB).mpr
    have e : B < 2*(n:ℝ) := by unfold B; exact_mod_cast hl
    linarith
  have hup : (n:ℝ)/B ≤ 1 := (div_le_iff₀ hB).mpr (by
    rw [one_mul]; unfold B; exact_mod_cast hu)
  have e : ∃ s : ℝ, 0 ≤ s ∧ F n ≤ s*(K*√B) ∧ s^2 * capacity m ≤ (n:ℝ)/B := by
    rcases cover m _ hm hlo hup with ⟨_,h⟩|⟨d,hd,s,v,hw,hv,h⟩
    · exact ⟨1,by norm_num, by rw [one_mul]; exact (mono hu).trans (sample j),h⟩
    · obtain ⟨hs,t,ht,hf⟩ := scale_word hK add sample hw (hd.trans hj)
      have hnt : n ≤ t := by
        apply Nat.cast_le (α := ℝ) |>.mp
        rw [ht]
        exact (div_le_iff₀ hB).mp hv
      exact ⟨s,hs,(mono hnt).trans (hf (by omega)),h⟩
  obtain ⟨s,hs,hf,h⟩ := e
  have hc : 0 ≤ capacity m := by
    have := capacity_mono hm
    linarith [start.2.1]
  have hp := Real.sqrt_le_sqrt ((le_div_iff₀ hB).mp h)
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hc), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hs] at hp
  refine (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans ?_
  calc
    _ = K * (s * √(capacity m) * √B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hK

theorem prefix_bound (hb : 0 < b) (hK : 0 ≤ K)
    (mono : Monotone F) (add : ∀ a b, F (a+b) ≤ F a + F b)
    (sample : ∀ i : ℕ, F (2^i*b) ≤ K*√((2^i*b:ℕ):ℝ))
    {m n : ℕ} (hm : 4 ≤ m) (hn : 2^m*b < n) :
    √(capacity m) * F n ≤ K * √(n:ℝ) := by
  have ex : ∃ j : ℕ, n ≤ 2^j*b :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb)⟩
  let j := Nat.find ex
  have hu : n ≤ 2^j*b := Nat.find_spec ex
  have hj : m+1 ≤ j := by
    by_contra! h
    exact hn.not_ge (hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have hl : 2^j*b < 2*n := by
    have h : ¬ n ≤ 2^(j-1)*b := Nat.find_min ex (show j-1 < j by omega)
    have he : (2:ℕ)^j = 2 * 2^(j-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [he, Nat.mul_assoc]
    omega
  exact cover_bound hb hK mono add sample hm hj hl hu

#print axioms scale_word
#print axioms cover_bound
#print axioms prefix_bound
end Sharp
end
end

/-! ## Comparison -/
section
noncomputable section
open Real Filter AP3Tail DyadicGreedy
namespace IntervalSampling

theorem prefix_transfer {b m : ℕ} (hb : 0 < b) (hm : 4 ≤ m)
    {L : ℝ} (hl : 0 ≤ L) (h : AP3.sampled b L) :
    AP3.upper (L / √(capacity m)) := by
  intro ε he
  have hc : 0 < √(capacity m) := Real.sqrt_pos_of_pos
    (lt_of_lt_of_le (by norm_num) (cap_lower hm))
  obtain ⟨J,hJ⟩ := h _ (mul_pos he hc)
  have H : ∀ i : ℕ, AP3.adjusted (2^i*(2^J*b)) ≤
      (L+ε*√(capacity m))*√((2^i*(2^J*b):ℕ):ℝ) := by
    intro i
    rw [← Nat.mul_assoc, ← pow_add]
    exact hJ _ (by omega)
  refine ⟨2^m*(2^J*b)+1, fun n hn => ?_⟩
  have u := Sharp.prefix_bound (b := 2^J*b) (K := L+ε*√(capacity m))
    (by positivity) (by positivity) AP3.adjusted_mono AP3.adjusted_sub H hm
    (show 2^m*(2^J*b) < n from hn)
  apply (mul_le_mul_iff_right₀ hc).mp
  refine u.trans_eq ?_
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hc.ne', mul_comm (√(capacity m)) ε]

theorem prefix_limsup {b m : ℕ} (hb : 0 < b) (hm : 4 ≤ m)
    (h : BddAbove (Set.range ratio)) :
    √(capacity m) * limsup ratio atTop ≤ limsup (sampleRatio b) atTop := by
  have hc := Real.sqrt_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/16) (cap_lower hm))
  have hs := sampled_limsup_nonneg h b
  have hu := (sampled_limsup_iff h b _).mpr le_rfl
  have hp := prefix_transfer hb hm hs ((sampled_iff hb _).mpr hu)
  have hi := (shifted_iff (div_nonneg hs hc.le)).mp hp
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp ((interval_limsup_iff h _).mp hi)

theorem close_prefixes {L S : ℝ} (hl : 0 ≤ L) (hs : 0 ≤ S)
    (h : ∀ m : ℕ, 4 ≤ m → √(capacity m) * L ≤ S) :
    √T * L ≤ S := by
  rcases hl.eq_or_lt with he|hp
  · rw [← he, mul_zero]
    exact hs
  apply (le_div_iff₀ hp).mp
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg hs hp.le, T_le (fun n => ?_)⟩
  have hu := (le_div_iff₀ hp).mpr (h (max 4 n) (le_max_left _ _))
  exact (capacity_mono (le_max_right _ _)).trans (Real.sqrt_le_iff.mp hu).2

/-- The exact transfer for the actual interval extremal function under the
classical Behrend boundedness input. Positivity of either limsup is not assumed. -/
theorem sharp_comparison {b : ℕ} (hb : 0 < b) (h : BddAbove (Set.range ratio)) :
    √T * limsup ratio atTop ≤ limsup (sampleRatio b) atTop ∧
    limsup (sampleRatio b) atTop ≤ limsup ratio atTop :=
  ⟨close_prefixes (ratio_limsup_nonneg h) (sampled_limsup_nonneg h b)
    (fun _ hm => prefix_limsup hb hm h), sampled_limsup_le h hb⟩

#print axioms prefix_transfer
#print axioms prefix_limsup
#print axioms close_prefixes
#print axioms sharp_comparison
end IntervalSampling
end
end

/-! ## Witness -/
section
/-! A monotone subadditive sequence attaining the limiting obstruction.
For fixed b the coins have lengths b, 2b, 4b, ... and square-root prices. -/
noncomputable section
open Real
namespace DyadicGreedy

def lengthAt (b k : ℕ) : ℝ := ((2^k*b:ℕ):ℝ)
def priceAt (b k : ℕ) : ℝ := √(lengthAt b k)

variable {b : ℕ}

theorem length_pos (hb : 0 < b) (j : ℕ) : 0 < lengthAt b j := by
  unfold lengthAt
  positivity

theorem price_pos (hb : 0 < b) (j : ℕ) : 0 < priceAt b j :=
  Real.sqrt_pos_of_pos (length_pos hb j)

theorem price_sq (b j : ℕ) : (priceAt b j)^2 = lengthAt b j := by
  unfold priceAt
  exact Real.sq_sqrt (by unfold lengthAt; positivity)

theorem length_mono (b : ℕ) : Monotone (lengthAt b) := by
  intro j k hj
  unfold lengthAt
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) hj))

theorem length_ratio (hb : 0 < b) {k j : ℕ} (h : k ≤ j) :
    lengthAt b k / lengthAt b j = (weight (j-k))^2 := by
  rw [weight_sq_exact]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, div_pow, one_pow]
  unfold lengthAt
  push_cast
  rw [pow_add]
  field_simp

theorem price_ratio (hb : 0 < b) {k j : ℕ} (h : k ≤ j) :
    priceAt b k / priceAt b j = weight (j-k) := by
  have t : 0 < priceAt b k / priceAt b j := div_pos (price_pos hb k) (price_pos hb j)
  have e : (priceAt b k / priceAt b j)^2 = (weight (j-k))^2 := by
    rw [div_pow, price_sq, price_sq, length_ratio hb h]
  exact (Real.sqrt_sq t.le).symm.trans ((congrArg Real.sqrt e).trans
    (Real.sqrt_sq (weight_pos _).le))

inductive Family (b : ℕ) : ℝ → ℝ → Prop
  | empty : Family b 0 0
  | inc (k : ℕ) {s v} : Family b s v → Family b (s + priceAt b k) (v + lengthAt b k)

theorem Family.nonneg {s v : ℝ} (f : Family b s v) : 0 ≤ s := by
  induction f with
  | empty => exact le_rfl
  | inc _ _ ih => exact add_nonneg ih (Real.sqrt_nonneg _)

theorem Family.combine {s v t u : ℝ} (f : Family b s v) (g : Family b t u) :
    Family b (s+t) (v+u) := by
  induction g with
  | empty => simpa only [add_zero] using f
  | inc k _ ih =>
    rw [← add_assoc, ← add_assoc]
    exact Family.inc k ih

theorem Family.normalize (hb : 0 < b) (j : ℕ) {s v : ℝ} (f : Family b s v)
    (h : s < priceAt b j) : Coins (s / priceAt b j) (v / lengthAt b j) := by
  induction f with
  | empty => simp only [zero_div]; exact Coins.empty
  | @inc k s v f ih =>
    have hk : k ≤ j := by
      by_contra! hbad
      have hle : priceAt b j ≤ priceAt b k := Real.sqrt_le_sqrt (length_mono b hbad.le)
      linarith [f.nonneg]
    rw [add_div, add_div, price_ratio hb hk, length_ratio hb hk]
    exact Coins.inc (j-k) (ih (by linarith [price_pos hb k]))

def charges (b n : ℕ) : Set ℝ := {s | ∃ v, Family b s v ∧ (n:ℝ) ≤ v}

def witness (b n : ℕ) : ℝ := sInf (charges b n)

theorem single (b j : ℕ) : priceAt b j ∈ charges b (2^j*b) := by
  refine ⟨lengthAt b j, ?_, le_rfl⟩
  simpa only [zero_add] using (Family.inc j (Family.empty (b:=b)))

theorem charges_nonempty (hb : 0 < b) (n : ℕ) : (charges b n).Nonempty := by
  obtain ⟨v, f, hv⟩ := single b n
  have h : n ≤ 2^n*b := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb)
  exact ⟨_, v, f, (Nat.cast_le.mpr h).trans hv⟩

theorem charges_bdd (b n : ℕ) : BddBelow (charges b n) := by
  refine ⟨0, ?_⟩
  rintro s ⟨v, f, _⟩
  exact f.nonneg

theorem witness_nonneg (hb : 0 < b) (n : ℕ) : 0 ≤ witness b n := by
  apply le_csInf (charges_nonempty hb n)
  rintro s ⟨v, f, _⟩
  exact f.nonneg

theorem witness_mono (hb : 0 < b) : Monotone (witness b) := by
  intro m n h
  apply le_csInf (charges_nonempty hb n)
  rintro s ⟨v, f, hv⟩
  exact csInf_le (charges_bdd b m) ⟨v,f,(Nat.cast_le.mpr h).trans hv⟩

theorem witness_sub (hb : 0 < b) (m n : ℕ) :
    witness b (m+n) ≤ witness b m + witness b n := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (charges_nonempty hb m)
  rintro s ⟨v, f, hv⟩
  rw [sub_le_iff_le_add, add_comm s]
  apply sub_le_iff_le_add.mp
  apply le_csInf (charges_nonempty hb n)
  rintro t ⟨u, g, hu⟩
  rw [sub_le_iff_le_add, add_comm t]
  exact csInf_le (charges_bdd b (m+n)) ⟨v+u, f.combine g, by rw [Nat.cast_add]; exact add_le_add hv hu⟩

theorem witness_lower (hb : 0 < b) {j n : ℕ} (h : T * lengthAt b j < n) :
    priceAt b j ≤ witness b n := by
  apply le_csInf (charges_nonempty hb n)
  rintro s ⟨v, f, hv⟩
  by_contra! hs
  have hc := (f.normalize hb j hs).bound ((div_lt_one (price_pos hb j)).mpr hs)
  exact (not_le.mpr (h.trans_le hv)) ((div_le_iff₀ (length_pos hb j)).mp hc)

theorem witness_sample (hb : 0 < b) (j : ℕ) :
    witness b (2^j*b) = √((2^j*b:ℕ):ℝ) := by
  refine le_antisymm (csInf_le (charges_bdd b _) (single b j)) (witness_lower hb (j:=j) ?_)
  exact mul_lt_of_lt_one_left (length_pos hb j) (lt_of_le_of_lt T_upper (by norm_num))

/-- Every coefficient strictly above √T fails at arbitrarily large indices
for this one sequence, even though all sampled ratios equal one. -/
theorem witness_sharp (hb : 0 < b) {c : ℝ} (hc : √T < c) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ √(n:ℝ) < c * witness b n := by
  have hcp : 0 < c := (Real.sqrt_pos_of_pos T_pos).trans hc
  have hgap : 0 < c^2 - T := by
    have hs := Real.sq_sqrt T_pos.le
    nlinarith [Real.sqrt_nonneg T]
  obtain ⟨j,hj⟩ := exists_nat_gt (max ((M:ℝ)/T) (1/(c^2-T)))
  have hlarge : (j:ℝ) ≤ lengthAt b j := by
    unfold lengthAt
    exact Nat.cast_le.mpr (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp (hj.trans_le hlarge)
  have hM : (M:ℝ) < T * lengthAt b j := by
    rw [mul_comm]
    exact (div_lt_iff₀ T_pos).mp hl
  have hcost : 1 < lengthAt b j * (c^2 - T) := (div_lt_iff₀ hgap).mp hu
  let n := ⌊T * lengthAt b j⌋₊ + 1
  have hn : T * lengthAt b j < n := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hn' : (n:ℝ) ≤ T * lengthAt b j + 1 := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (mul_pos T_pos (length_pos hb j)).le) le_rfl
  have hsq : (n:ℝ) < (c * priceAt b j)^2 := by
    rw [mul_pow, price_sq]
    linarith
  have hstrict : √(n:ℝ) < c * priceAt b j := by
    have ht := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hsq
    rwa [Real.sqrt_sq (mul_pos hcp (price_pos hb j)).le] at ht
  exact ⟨n, Nat.cast_le.mp (hM.trans hn).le,
    hstrict.trans_le (mul_le_mul_of_nonneg_left (witness_lower hb hn) hcp.le)⟩

theorem sharp_example (b : ℕ) (hb : 0 < b) :
    ∃ F : ℕ → ℝ, (∀ n, 0 ≤ F n) ∧ Monotone F ∧
      (∀ m n, F (m+n) ≤ F m + F n) ∧
      (∀ j : ℕ, F (2^j*b) = √((2^j*b:ℕ):ℝ)) ∧
      ∀ c : ℝ, √T < c → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ √(n:ℝ) < c * F n :=
  ⟨witness b, witness_nonneg hb, witness_mono hb, witness_sub hb,
    witness_sample hb, fun _ hc M => witness_sharp hb hc M⟩

#print axioms sharp_example
#print axioms witness_sub
#print axioms witness_sample
end DyadicGreedy
end
end

/-! ## Optimal -/
section
noncomputable section
open Real Filter AP3Tail DyadicGreedy
namespace IntervalSampling

/-- The sharp comparison at all actual interval lengths and any fixed positive b.
The identity with Mathlib's Roth number supplies the boundedness premise. -/
theorem interval_comparison {b : ℕ} (hb : 0 < b) :
    √T * limsup ratio atTop ≤ limsup (sampleRatio b) atTop ∧
    limsup (sampleRatio b) atTop ≤ limsup ratio atTop :=
  sharp_comparison hb ratio_bounded

/-- A uniform transfer factor. The threshold may depend on F and c.
Quantifying over c below a is the eventual version of a limsup bound. -/
def admissible (b : ℕ) (a : ℝ) : Prop :=
  ∀ F : ℕ → ℝ, (∀ n, 0 ≤ F n) → Monotone F →
    (∀ m n, F (m+n) ≤ F m + F n) →
    (∀ j : ℕ, F (2^j*b) ≤ √((2^j*b:ℕ):ℝ)) →
    ∀ c : ℝ, c < a → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → c * F n ≤ √(n:ℝ)

theorem exact_factor {b : ℕ} (hb : 0 < b) :
    IsGreatest {a : ℝ | admissible b a} (√T) := by
  constructor
  · intro F nonneg mono sub sample c hc
    have ht : ∃ m : ℕ, 4 ≤ m ∧ c ≤ √(capacity m) := by
      by_contra! h
      have h₀ := (Real.sqrt_nonneg _).trans (h 4 le_rfl).le
      have u := close_prefixes (L := 1) (by norm_num) h₀
        (fun i hi => by rw [mul_one]; exact (h i hi).le)
      rw [mul_one] at u
      exact hc.not_ge u
    obtain ⟨m,hm,hc'⟩ := ht
    refine ⟨2^m*b+1, fun n hn => ?_⟩
    have su : ∀ j : ℕ, F (2^j*b) ≤ 1 * √((2^j*b:ℕ):ℝ) := by simpa using sample
    have h := Sharp.prefix_bound hb (show (0:ℝ) ≤ 1 by norm_num) mono sub su hm
      (show 2^m*b < n from hn)
    rw [one_mul] at h
    exact (mul_le_mul_of_nonneg_right hc' (nonneg n)).trans h
  · intro a ha
    by_contra! h
    obtain ⟨c,hc,hca⟩ := exists_between h
    obtain ⟨F,hn,hm,hs,hf,hsharp⟩ := sharp_example b hb
    obtain ⟨M,hM⟩ := ha F hn hm hs (fun j => (hf j).le) c hca
    obtain ⟨n,hl,hu⟩ := hsharp c hc M
    exact hu.not_ge (hM n hl)

#print axioms interval_comparison
#print axioms exact_factor
end IntervalSampling
end
end

/-! ## Enclosure -/
section
/-!
A rational enclosure of the limiting square-root factor.
The check computes the first 44 greedy decisions, grouping successive
rejections using monotonicity of the weights.
-/
noncomputable section
open Real
namespace DyadicGreedy

private theorem shift_two (a k : ℕ) : weight (a+2*k) = weight a / 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ, ← div_div, ← ih]
    linarith [weight_two (a+2*k)]

private theorem unit_bounds :
    7071067811865475 / 10000000000000000 < weight 1 ∧
    weight 1 < 7071067811865476 / 10000000000000000 := by
  have h := weight_sq_exact 1
  have hpos := weight_pos 1
  constructor <;> nlinarith

private theorem skip_to {n k : ℕ} (hn : n ≤ k) (hs : 1 ≤ cost n + weight k) :
    cost k = cost n ∧ capacity k = capacity n := by
  induction k, hn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hnk ih =>
    have h := ih (hs.trans (add_le_add_right (weight_down k) _))
    have hnot : ¬cost k + weight (k+1) < 1 := by rw [h.1]; exact not_lt.mpr hs
    rw [cap_skip hnot, cost, ite_eq_right hnot]
    exact h

private theorem leap {n p : ℕ} {s v a b : ℝ}
    (h : cost n = s ∧ capacity n = v) (hp : n ≤ p)
    (hs : 1 ≤ s + weight p) (ht : s + weight (p+1) < 1)
    (ha : s + weight (p+1) = a) (hb : v + (1/2:ℝ)^(p+1) = b) :
    cost (p+1) = a ∧ capacity (p+1) = b := by
  obtain ⟨hc, hv⟩ := skip_to hp (by rwa [h.1])
  have take : cost p + weight (p+1) < 1 := by rwa [hc, h.1]
  rw [cap_take take, cost, ite_eq_left take, hc, hv, h.1, h.2, weight_sq_exact]
  exact ⟨ha, hb⟩

set_option maxHeartbeats 1200000 in
theorem capacity44 : capacity 44 = 9914936332560 / (2:ℝ)^44 := by
  obtain ⟨lo, hi⟩ := unit_bounds
  have h4 : cost 4 = weight 1 + 1/4 ∧ capacity 4 = 9/16 := ⟨start.1, start.2.1⟩
  have w0 : weight 0 = 1 := rfl
  have w9 : weight 9 = weight 1 / 2^4 := shift_two 1 4
  have w10 : weight 10 = weight 0 / 2^5 := shift_two 0 5
  have h10 : cost 10 = 9/32 + weight 1 ∧ capacity 10 = 577/1024 := by
    apply leap (p := 9) h4 (by decide)
    · rw [w9]; linarith only [lo]
    · rw [w10, w0]; linarith only [hi]
    · rw [w10, w0]; ring
    · norm_num
  have w12 : weight 12 = weight 0 / 2^6 := shift_two 0 6
  have w13 : weight 13 = weight 1 / 2^6 := shift_two 1 6
  have h13 : cost 13 = 9/32 + 65/64 * weight 1 ∧ capacity 13 = 4617/8192 := by
    apply leap (p := 12) h10 (by decide)
    · rw [w12, w0]; linarith only [lo]
    · rw [w13]; linarith only [hi]
    · rw [w13]; ring
    · norm_num
  have w21 : weight 21 = weight 1 / 2^10 := shift_two 1 10
  have w22 : weight 22 = weight 0 / 2^11 := shift_two 0 11
  have h22 : cost 22 = 577/2048 + 65/64 * weight 1 ∧ capacity 22 = 2363905/4194304 := by
    apply leap (p := 21) h13 (by decide)
    · rw [w21]; linarith only [lo]
    · rw [w22, w0]; linarith only [hi]
    · rw [w22, w0]; ring
    · norm_num
  have w26 : weight 26 = weight 0 / 2^13 := shift_two 0 13
  have w27 : weight 27 = weight 1 / 2^13 := shift_two 1 13
  have h27 : cost 27 = 577/2048 + 8321/8192 * weight 1 ∧ capacity 27 = 75644961/134217728 := by
    apply leap (p := 26) h22 (by decide)
    · rw [w26, w0]; linarith only [lo]
    · rw [w27]; linarith only [hi]
    · rw [w27]; ring
    · norm_num
  have w31 : weight 31 = weight 1 / 2^15 := shift_two 1 15
  have w32 : weight 32 = weight 0 / 2^16 := shift_two 0 16
  have h32 : cost 32 = 18465/65536 + 8321/8192 * weight 1 ∧
      capacity 32 = 2420638753/4294967296 := by
    apply leap (p := 31) h27 (by decide)
    · rw [w31]; linarith only [lo]
    · rw [w32, w0]; linarith only [hi]
    · rw [w32, w0]; ring
    · norm_num
  have w35 : weight 35 = weight 1 / 2^17 := shift_two 1 17
  have w36 : weight 36 = weight 0 / 2^18 := shift_two 0 18
  have h36 : cost 36 = 73861/262144 + 8321/8192 * weight 1 ∧
      capacity 36 = 38730220049/68719476736 := by
    apply leap (p := 35) h32 (by decide)
    · rw [w35]; linarith only [lo]
    · rw [w36, w0]; linarith only [hi]
    · rw [w36, w0]; ring
    · norm_num
  have w39 : weight 39 = weight 1 / 2^19 := shift_two 1 19
  have w40 : weight 40 = weight 0 / 2^20 := shift_two 0 20
  have h40 : cost 40 = 295445/1048576 + 8321/8192 * weight 1 ∧
      capacity 40 = 619683520785/1099511627776 := by
    apply leap (p := 39) h36 (by decide)
    · rw [w39]; linarith only [lo]
    · rw [w40, w0]; linarith only [hi]
    · rw [w40, w0]; ring
    · norm_num
  have w44 : weight 44 = weight 0 / 2^22 := shift_two 0 22
  have last : 1 ≤ cost 40 + weight 44 := by
    rw [h40.1, w44, w0]
    linarith only [lo]
  rw [(skip_to (by decide) last).2, h40.2]
  norm_num

theorem enclosure :
    7507322285142 / 10000000000000 < √T ∧ √T < 7507322285143 / 10000000000000 := by
  have h := T_prefix 44
  rw [capacity44] at h
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    exact lt_of_lt_of_le (by norm_num) h.1
  · apply Real.sqrt_lt' (by norm_num) |>.mpr
    exact lt_of_le_of_lt h.2 (by norm_num)

#print axioms capacity44
#print axioms enclosure
end DyadicGreedy
end
end

/-! ## Stability -/
section
/-! A uniform gain for all normalized lengths below any fixed greedy
prefix. The slack in the two squared-price inequalities permits
the tail factor 7/6 in place of 8/7. -/
noncomputable section
open Real
namespace DyadicGreedy

private theorem halves_gain (s w V T : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hw4 : w ≤ 1/4)
    (hT : 9/16 ≤ T) (hV : T ≤ V + 7/6*w^2) (hS : 19/20 ≤ s+w)
    (hnorm : 2/3*w^2 ≤ 1-s-w) :
    (s+w/Real.sqrt 2)^2*T ≤ V ∧ (s+w)^2*T ≤ V+w^2/2 := by
  have rt : (0:ℝ) < √2 := by positivity
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have rlo : (7:ℝ)/5 ≤ √2 := by nlinarith
  have rhi : √(2:ℝ) ≤ 3/2 := by nlinarith
  have lw : 2/3*w ≤ w/√2 := by
    apply (le_div_iff₀ rt).mpr
    nlinarith [mul_le_mul_of_nonneg_left rhi hw.le]
  have uw : w/√2 ≤ 5/7*w := by
    apply (div_le_iff₀ rt).mpr
    nlinarith [mul_le_mul_of_nonneg_left rlo hw.le]
  have ht : 0 ≤ T := by linarith
  constructor
  · let x := s+w/√2
    have h0 : 0 ≤ x := by unfold x; positivity
    have a : 2/7*w ≤ 1-x := by unfold x; nlinarith [sq_nonneg w]
    have b : 11/6 ≤ 1+x := by unfold x; linarith
    have c := mul_le_mul a b (by norm_num) (by linarith)
    have d := mul_le_mul c hT (by norm_num) (by nlinarith)
    change x^2*T ≤ V
    nlinarith [mul_le_mul_of_nonneg_left hw4 hw.le]
  · have a : 2/3*w^2 ≤ 1-(s+w) := by linarith
    have b : 39/20 ≤ 1+(s+w) := by linarith
    have c := mul_le_mul a b (by norm_num) (by nlinarith)
    have d := mul_le_mul c hT (by norm_num) (by nlinarith)
    nlinarith [sq_nonneg w]

def gain (m : ℕ) : ℝ := T + (1/2:ℝ)^m / 42

theorem gain_gt (m : ℕ) : T < gain m := by
  unfold gain
  exact lt_add_of_pos_right _ (by positivity)

theorem gain_bound {m n : ℕ} (h : n+1 ≤ m) :
    gain m ≤ capacity n + 7/6 * (weight (n+1))^2 := by
  have ht : T ≤ capacity n + 8/7 * (weight (n+1))^2 := T_le (fun j => cap_bound j n)
  have hw : (weight m)^2 ≤ (weight (n+1))^2 := by
    nlinarith [weight_anti h, weight_pos m]
  unfold gain
  rw [← weight_sq_exact]
  linarith

private theorem local_gain {m n : ℕ} {x : ℝ} (hm : n+1 ≤ m) (hn : 3 ≤ n)
    (hl : capacity n < x) (hu : x ≤ capacity (n+1)) :
    ∃ d ≤ n+2, ∃ s v, Word d s v ∧ x ≤ v ∧ s^2 * gain m ≤ x := by
  have ht : takeBit n := by
    by_contra h
    linarith [cap_skip h]
  have hcn : cost (n+1) = cost n + weight (n+1) := by
    unfold takeBit at ht
    rw [cost]
    simp only [ht, ↓reduceIte]
  have hc : 0 ≤ cost n := by
    have t := cost_mono (Nat.zero_le n)
    rwa [cost] at t
  have hn' : 4 ≤ n+1 := by omega
  have hw : weight (n+1) ≤ 1/4 := (weight_anti hn').trans_eq start.2.2
  have hd : 9/16 ≤ gain m := T_lower.trans (gain_gt m).le
  have hs : 19/20 ≤ cost n + weight (n+1) := by
    linarith [cost_mono hn', start.1, one_bounds.1]
  have hg : 2/3 * (weight (n+1))^2 ≤ 1 - cost n - weight (n+1) := by
    linarith [cost_gap (n+1) hn']
  obtain ⟨a,b⟩ := halves_gain _ _ _ _ hc (weight_pos (n+1)) hw hd (gain_bound hm) hs hg
  by_cases half : x ≤ capacity n + (weight (n+1))^2 / 2
  · refine ⟨n+2, le_rfl, _, _, Word.add (Word.skip (feasible n).1), ?_, ?_⟩
    · linarith [weight_sq (n+1)]
    · exact a.trans hl.le
  · refine ⟨n+1, by omega, _, _, (feasible (n+1)).1, hu, ?_⟩
    rw [hcn]
    exact b.trans (le_of_not_ge half)

theorem prefix_gain {m : ℕ} {x : ℝ} (hx : 1/2 < x) (hu : x ≤ capacity m) :
    ∃ d ≤ m+1, ∃ s v, Word d s v ∧ x ≤ v ∧ √(gain m) * s ≤ √x := by
  have hex : ∃ i : ℕ, x ≤ capacity i := ⟨m, hu⟩
  have hs := Nat.find_spec hex
  have hmin := Nat.find_min' hex hu
  have hn : 3 < Nat.find hex := by
    by_contra! h
    linarith [capacity_mono h, cap_three]
  cases e : Nat.find hex with
  | zero => omega
  | succ n =>
    have hl : capacity n < x := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
    rw [e] at hs
    obtain ⟨d,hd,s,v,w,hv,ht⟩ := local_gain (m:=m) (by omega) (by omega) hl hs
    refine ⟨d, by omega, s, v, w, hv, ?_⟩
    have hg : 0 ≤ gain m := (T_pos.trans (gain_gt m)).le
    have hw : 0 ≤ s := (word_bounds w).1
    have hsq : (√(gain m) * s)^2 ≤ x := by
      rw [mul_pow, Real.sq_sqrt hg, mul_comm]
      exact ht
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hw)] at h

/-- The coefficient is uniform for the entire normalized interval
(1/2, capacity m]. The bound on depth includes the possible half-coin. -/
theorem stability_cover (m : ℕ) (_hm : 4 ≤ m) :
    ∃ a : ℝ, √T < a ∧ ∀ x : ℝ, 1/2 < x → x ≤ capacity m →
      ∃ d ≤ m+1, ∃ s v, Word d s v ∧ x ≤ v ∧ a * s ≤ √x := by
  exact ⟨√(gain m), Real.sqrt_lt_sqrt T_pos.le (gain_gt m), fun _ hx hu => prefix_gain hx hu⟩

#print axioms prefix_gain
#print axioms stability_cover
end DyadicGreedy
end
end

/-! ## Localization -/
section
noncomputable section
open Real DyadicGreedy
namespace Sharp

/-- A peak exceeding the improved comparison bound must have a
specific phase relative to the next sampled exponent. -/
theorem localization {b j m n : ℕ} {F : ℕ → ℝ} {K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (mono : Monotone F) (add : ∀ a b, F (a+b) ≤ F a + F b)
    (sample : ∀ i : ℕ, F (2^i*b) ≤ K*√((2^i*b:ℕ):ℝ))
    (hj : m+1 ≤ j) (hl : 2^j*b < 2*n) (hu : n ≤ 2^j*b)
    (peak : K * √(n:ℝ) < √(gain m) * F n) :
    capacity m < (n:ℝ) / ((2^j*b:ℕ):ℝ) ∧ (n:ℝ) / ((2^j*b:ℕ):ℝ) < gain m := by
  let B := ((2^j*b:ℕ):ℝ)
  have hB : 0 < B := by unfold B; positivity
  have hlo : 1/2 < (n:ℝ)/B := by
    apply (lt_div_iff₀ hB).mpr
    have e : B < 2*(n:ℝ) := by unfold B; exact_mod_cast hl
    linarith
  have hg : 0 ≤ gain m := (T_pos.trans (gain_gt m)).le
  constructor
  · by_contra! h
    obtain ⟨d,hd,s,v,hw,hv,ht⟩ := prefix_gain hlo h
    obtain ⟨_,t,he,hf⟩ := scale_word hK add sample hw (hd.trans hj)
    have hn : n ≤ t := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [he]
      exact (div_le_iff₀ hB).mp hv
    have hp : √(gain m) * s * √B ≤ √(n:ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)] at ht
      exact (le_div_iff₀ (Real.sqrt_pos_of_pos hB)).mp ht
    apply peak.not_ge
    calc
      _ ≤ √(gain m) * (s * (K * √B)) := mul_le_mul_of_nonneg_left
        ((mono hn).trans (hf (by omega))) (Real.sqrt_nonneg _)
      _ = K * (√(gain m) * s * √B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hK
  · by_contra! h
    have hp := Real.sqrt_le_sqrt ((le_div_iff₀ hB).mp h)
    rw [Real.sqrt_mul hg] at hp
    apply peak.not_ge
    calc
      _ ≤ √(gain m) * (K * √B) := mul_le_mul_of_nonneg_left
        ((mono hu).trans (sample j)) (Real.sqrt_nonneg _)
      _ = K * (√(gain m) * √B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hK

#print axioms localization
end Sharp
end
end

/-! ## Result -/
section
noncomputable section
open Filter Real Topology DyadicGreedy
namespace IntervalSampling

/-- The exact interval question, in terms of Mathlib's maximum. -/
def G (N : ℕ) : ℝ :=
  Real.log ((N:ℝ) / (rothNumberNat N:ℝ)) / √(Real.log (N:ℝ) / Real.log 2)

theorem G_eq : G = AP3Tail.ratio := by
  funext n
  simp only [G, AP3Tail.ratio, AP3Tail.r3_eq_roth]

theorem repeated_squaring {b : ℕ} (hb : 0 < b) :
    7507322285142 / 10000000000000 < √T ∧
    √T < 7507322285143 / 10000000000000 ∧
    √T * limsup G atTop ≤ limsup (fun j : ℕ => G (2^(2^j*b))) atTop ∧
    limsup (fun j : ℕ => G (2^(2^j*b))) atTop ≤ limsup G atTop ∧
    (Tendsto (fun j : ℕ => G (2^(2^j*b))) atTop (𝓝 0) ↔ Tendsto G atTop (𝓝 0)) ∧
    IsGreatest {a : ℝ | admissible b a} (√T) := by
  rw [G_eq]
  exact ⟨enclosure.1, enclosure.2, (interval_comparison hb).1, (interval_comparison hb).2,
    zero_criterion hb, exact_factor hb⟩

#print axioms repeated_squaring
end IntervalSampling
end
end
