import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpened scalar affine-cut payoff for the rate 1151/2000

The scaled intercept is b = 4β. The low threshold is a.
The difference (P (z+s) - P z) / (2*s) is the positive-part primitive
for a rising affine function on the unit interval. We combine the
numerators first to avoid using division inside the comparison.
-/

noncomputable section
namespace AffineCap.Tight
set_option maxHeartbeats 1200000

def P (z : ℝ) : ℝ := (max z 0)^2
def h (a : ℝ) : ℝ := 259893 / 500000 - a/2
def r (a : ℝ) : ℝ := 391107 / 500000 + a/2

def J (c s : ℝ) : ℝ := P (c+s) - 2*P c + P (c-s)

def numerator (p s a : ℝ) : ℝ :=
  J (p+1-a) s + h a * (P (p+s) - P p) +
    (1-r a) * (P p - P (p-s)) - 2 * (P (p+s-a) - P (p-a))

def G (b s a : ℝ) : ℝ := numerator (b-1) s a / (2*s)

private lemma posP {x : ℝ} (hx : 0 ≤ x) : P x = x^2 := by
  simp [P, max_eq_left hx]

private lemma negP {x : ℝ} (hx : x ≤ 0) : P x = 0 := by
  simp [P, max_eq_right hx]

private lemma nonnegP (x : ℝ) : 0 ≤ P x := sq_nonneg _

private lemma le_sqP (x : ℝ) : P x ≤ x^2 := by
  rcases le_total x 0 with hx|hx
  · rw [negP hx]
    exact sq_nonneg _
  · rw [posP hx]

private lemma J_upper (c s : ℝ) (hs : 0 < s) : J c s ≤ 2*s^2 := by
  unfold J
  rcases le_total 0 c with hc|hc
  · rw [posP hc]
    linarith only [le_sqP (c+s), le_sqP (c-s)]
  · rw [negP hc, negP (show c-s ≤ 0 by linarith)]
    rcases le_total 0 (c+s) with hu|hu
    · rw [posP hu]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hu]
    · rw [negP hu]
      nlinarith [sq_nonneg s]

private lemma increment (p s a : ℝ) (hs : 0 < s) :
    0 ≤ P (p+s-a) - P (p-a) ∧
      2*s*(p+s/2-a) ≤ P (p+s-a) - P (p-a) := by
  rcases le_total (p-a) 0 with ht|ht
  · rw [negP ht]
    rcases le_total (p+s-a) 0 with hu|hu
    · rw [negP hu]
      constructor
      · norm_num
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hu]
    · rw [posP hu]
      constructor
      · linarith [sq_nonneg (p+s-a)]
      · linarith [sq_nonneg (p-a)]
  · rw [posP ht, posP (show 0 ≤ p+s-a by linarith)]
    constructor
    · nlinarith [mul_nonneg hs.le ht]
    · exact le_of_eq (by ring)

/- Cases where the intercept is above the first quarter. -/

private lemma long_left (p s a : ℝ) (hs : 0 < s)
    (hv : p+s ≤ 1) (hsp : s ≤ p) :
    numerator p s a ≤ 387/250*s := by
  have hp : 0 ≤ p := by linarith
  have hq : (184393/250000-p)*p + 1151/1000*s ≤ (387:ℝ)/500 := by
    linarith only [sq_nonneg (p-184393/500000), hsp, hv]
  have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*s by linarith)
  obtain ⟨hz, he⟩ := increment p s a hs
  have hinc : 2*s*p*(p-a) ≤ 2*(P (p+s-a) - P (p-a)) := by
    rcases le_total p a with hpa|hpa
    · have hn := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (show 0 ≤ 2*s by linarith) hp) (sub_nonpos.mpr hpa)
      linarith
    · have ht := mul_nonneg (show 0 ≤ 2*s by linarith)
        (mul_nonneg (show 0 ≤ 2-p by linarith) (sub_nonneg.mpr hpa))
      linarith only [ht, he, sq_nonneg s]
  unfold numerator h r
  rw [posP hp, posP (show 0 ≤ p+s by linarith), posP (sub_nonneg.mpr hsp)]
  linarith only [J_upper (p+1-a) s hs, hm, hinc]

private lemma short_left (p s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a)
    (hv : p+s ≤ 1) (hps : p ≤ s) (hap : a ≤ p) :
    numerator p s a ≤ 387/250*s := by
  have hp : 0 ≤ p := ha.trans hap
  have hq : (184393/250000-p)*p + 651/1000*s ≤ (387:ℝ)/500 := by
    linarith only [sq_nonneg (p-21643/500000), hp, hv]
  have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*s by linarith)
  have hn := mul_nonneg (show 0 ≤ 2*s by linarith)
      (mul_nonneg (show 0 ≤ 2-p by linarith) (sub_nonneg.mpr hap))
  have hr := mul_nonneg (show 0 ≤ 391107/500000 + a/2 by linarith) (sq_nonneg (s-p))
  have hl := mul_nonneg hp (show 0 ≤ 2*s-p by linarith)
  unfold numerator h r
  rw [posP hp, posP (show 0 ≤ p+s by linarith), negP (sub_nonpos.mpr hps)]
  linarith only [J_upper (p+1-a) s hs, hm, hn, hr, hl, (increment p s a hs).2]


private def F (p s a : ℝ) : ℝ := h a * P (p+s) - 151/500 * P p

private lemma F_local (p s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hps : p ≤ s) :
    F p s a ≤ 9/5*s^2 := by
  have hu := mul_le_mul_of_nonneg_right
    (show h a ≤ 13/25 by unfold h; linarith) (nonnegP (p+s))
  unfold F
  rcases le_total p 0 with hp|hp
  · rcases le_total (p+s) 0 with hv|hv
    · rw [negP hp, negP hv]
      nlinarith [sq_nonneg s]
    · rw [negP hp, posP hv]
      rw [posP hv] at hu
      linarith only [hu, sq_nonneg s,
        mul_nonpos_of_nonpos_of_nonneg hp (show 0 ≤ p+2*s by linarith)]
  · have hv : 0 ≤ p+s := by linarith
    rw [posP hp, posP hv]
    rw [posP hv] at hu
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hps)
      (show 0 ≤ 1258*s+218*p by linarith), sq_nonneg s]

private lemma lower_cubic (v : ℝ) (hv : 0 ≤ v) :
    (13/25-v/2)*v^2 ≤ 9/100 := by
  linarith only [mul_nonneg (sq_nonneg (v-52/75))
    (show 0 ≤ v/2 + 52/300 by linarith)]


private lemma middle_cubic (v : ℝ) (hv : 0 ≤ v) :
    (67/100-v/2)*v^2 ≤ 9/50 := by
  linarith only [mul_nonneg (sq_nonneg (v-67/75))
    (show 0 ≤ v/2 + 67/300 by linarith)]

private lemma upper_cubic (v : ℝ) (hv : 0 ≤ v) :
    (3/4-v/2)*v^2 ≤ 1/4 := by
  linarith only [mul_nonneg (sq_nonneg (v-1))
    (show 0 ≤ v/2 + 1/4 by linarith)]

/- A piecewise affine majorant in the translated variable d = v-a. -/
private def cap (d : ℝ) : ℝ :=
  if d ≤ 0 then 9/100 else
  if d ≤ 3/10 then 9/100 + 3/10*d else
  if d ≤ 23/50 then 39/800 + 7/16*d else 1/50 + d/2

private lemma cubic_envelope (v a : ℝ) (hv : v ≤ 1) (ha : 0 ≤ a) :
    h a * P v ≤ cap (v-a) := by
  rcases le_total v 0 with hv0|hv0
  · rw [negP hv0, cap, ite_eq_left (show v-a ≤ 0 by linarith)]
    norm_num
  rw [posP hv0]
  have hm := mul_le_mul_of_nonneg_right
    (show h a ≤ 13/25 - a/2 by unfold h; linarith) (sq_nonneg v)
  unfold cap
  split
  next hd =>
    linarith only [hm, lower_cubic v hv0,
      mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg v)]
  next hd =>
    split
    next he =>
      have h0 := mul_le_mul_of_nonneg_left (lower_cubic v hv0) (sub_nonneg.mpr he)
      have h1 := mul_le_mul_of_nonneg_left (middle_cubic v hv0) (le_of_not_ge hd)
      linarith only [h0, h1, hm]
    next he =>
      split
      next hf =>
        have h0 := mul_le_mul_of_nonneg_left (middle_cubic v hv0) (sub_nonneg.mpr hf)
        have h1 := mul_le_mul_of_nonneg_left (upper_cubic v hv0)
          (sub_nonneg.mpr (le_of_not_ge he))
        linarith only [h0, h1, hm]
      next hf =>
        have hw : 0 ≤ 1-v^2 := by
          linarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1+v by linarith)]
        have h1 := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hf)) hw
        linarith only [h1, hm, upper_cubic v hv0]

private lemma F_global (p s a : ℝ) (hv : p+s ≤ 1) (ha : 0 ≤ a) :
    F p s a ≤ cap (p+s-a) := by
  unfold F
  linarith only [cubic_envelope (p+s) a hv ha, nonnegP p]

private lemma quadratic_envelope (x f : ℝ) (hx : 2/5 ≤ x)
    (hf : f ≤ cap (x-1)) :
    f - 2*P (x-1) ≤ -x^2 + 387/250*x - 149769/500000 := by
  unfold cap at hf
  split at hf
  next ht =>
    rw [negP ht]
    linarith only [hf, hx, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1-x by linarith)]
  next ht =>
    rw [posP (le_of_not_ge ht)]
    split at hf
    next hu =>
      linarith only [hf, hu, sq_nonneg (x-13/10)]
    next hu =>
      split at hf
      next hw =>
        linarith only [hf, sq_nonneg (x-5779/4000)]
      next hw =>
        linarith only [hf, sq_nonneg (x-369/250)]

private lemma J_cases (c s f : ℝ) (hs : 0 < s) (hl : f ≤ 9/5*s^2)
    (hg : f ≤ cap (c+s-1)) :
    J c s + f - 2*P (c+s-1) ≤ 387/250*s := by
  rcases le_total s (2/5) with ht|ht
  · linarith only [J_upper c s hs, hl, nonnegP (c+s-1),
      mul_nonneg hs.le (sub_nonneg.mpr ht), hs]
  unfold J
  rcases le_total (c+s) (2/5) with hx|hx
  · have hm : c+s-1 ≤ 0 := by linarith
    rw [cap, ite_eq_left hm] at hg
    rw [negP (show c ≤ 0 by linarith), negP (show c-s ≤ 0 by linarith), negP hm]
    have hu : P (c+s) ≤ (2/5:ℝ)^2 := by
      unfold P
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le hx (by norm_num)) 2
    linarith
  have hq := quadratic_envelope (c+s) f hx hg
  rw [posP (show 0 ≤ c+s by linarith)]
  rcases le_total c 0 with hc|hc
  · rw [negP hc, negP (show c-s ≤ 0 by linarith)]
    linarith only [hq, hc]
  rw [posP hc]
  rcases le_total (c-s) 0 with hk|hk
  · rw [negP hk]
    linarith only [hq, sq_nonneg (c-387/1000)]
  rw [posP hk]
  linarith only [hq, sq_nonneg (s-387/1000),
    mul_nonneg hk (show 0 ≤ c+3*s-387/250 by linarith)]

private lemma core (p s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a)
    (hv : p+s ≤ 1) (hps : p ≤ s) (hpa : p ≤ a) :
    numerator p s a ≤ 387/250*s := by
  have ht : p+1-a+s-1 = p+s-a := by ring
  have hg := F_global p s a hv ha
  rw [← ht] at hg
  have hk := J_cases (p+1-a) s (F p s a) hs (F_local p s a hs ha hps) hg
  rw [ht] at hk
  unfold numerator
  rw [negP (sub_nonpos.mpr hps), negP (sub_nonpos.mpr hpa)]
  unfold F h at hk
  unfold h r
  linarith only [hk]

/-- The payoff estimate on the entire admissible triangle of affine cuts.
The scalar bound also holds without the lower bound on the intercept
and without the upper bound on the threshold. -/
theorem G_le (b s a : ℝ) (_hb : 0 ≤ b) (hs : 0 < s)
    (hu : b+s ≤ 2) (ha : 0 ≤ a) (_ha' : a ≤ 1) : G b s a ≤ 387/500 := by
  have hv : b-1+s ≤ 1 := by linarith
  have hn : numerator (b-1) s a ≤ 387/250*s := by
    rcases le_total s (b-1) with hsp|hps
    · exact long_left (b-1) s a hs hv hsp
    rcases le_total a (b-1) with hap|hpa
    · exact short_left (b-1) s a hs ha hv hps hap
    exact core (b-1) s a hs ha hv hps hpa
  apply (div_le_iff₀ (show 0 < 2*s by linarith)).mpr
  linarith only [hn]

#print axioms G_le

end AffineCap.Tight
