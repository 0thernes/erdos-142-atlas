import Concentrated
import FiveUniform

/-!
Specialize the parameter choices of FiveUniform to the least cube witness.
The shell loss is now linear because the two fibres cost 100 H² m².
-/
namespace SharpShell
open FiveAsymptotic FiveUniform DigitsWide Interval

def K : ℕ := 2 * 4 * 3 * 100 * 32 * 2^20

private theorem ratio {u t d : ℕ} (hu : 0 < u) (ht : t ≤ u)
    (hw : 5^(u^3) ≤ 3^(u^3) * 2^(t^3))
    (hd : d = (2*u*u*u)/(t*t)+1) : 5^d ≤ 4 * 3^d * 2^(2*t) := by
  have h₁ : t^3 * d ≤ (u^3) * (2*t+1) := by
    calc
      _ = t * ((t*t) * ((2*u*u*u)/(t*t))) + t^3 := by rw [hd]; ring
      _ ≤ t * (2*u*u*u) + u^3 := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) (Nat.pow_le_pow_left ht _)
      _ = _ := by ring
  have h₂ : (t^3*d)/(u^3) ≤ 2*t+1 := Nat.div_le_of_le_mul h₁
  calc
    _ ≤ 2 * 3^d * 2^((t^3*d)/(u^3)) := uniform_log (Nat.pow_pos hu) hw d
    _ ≤ 2 * 3^d * 2^(2*t+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h₂)
    _ = _ := by rw [pow_succ]; ring

private theorem width (u : ℕ) (hu : 16 ≤ u) :
    ∃ H : ℕ, 0 < H ∧ 8*u+1 ≤ H*H ∧ H*H ≤ 32*(u+1) := by
  let a := Nat.sqrt (8*u+1)
  have ha : a*a ≤ 8*u+1 := Nat.sqrt_le _
  have hl : 8*u+1 < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  refine ⟨a+1, by omega, hl.le, ?_⟩
  nlinarith

private theorem aggregate {N s d m t H u : ℕ}
    (hs : 0 < s) (ho : s%2 = 1) (hm : 1 < m) (fit : (15*s)^d ≤ N)
    (hh : 0 < H) (hd : d ≤ H*H) (ht : t ≤ H*H) (hH : H*H ≤ 32*(u+1))
    (hm' : m = 2^(t+10)) (dom : d*(15*s)*(15*s) ≤ m^t)
    (logw : 5^d ≤ 4*3^d*2^(2*t)) (near : N ≤ 2*(15*s)^d) :
    N ≤ K * (u+1) * 2^(6*t) * r 5 N := by
  have count := concentrated_bound s d m t N H hs ho hm fit hh hd ht
  have hpow : 4^t * ((m+3)/4)^t = m^t := by
    rw [hm']
    exact pow2_inner_exact (by omega) t
  have hbase : 3^d * (15*s)^d = 5^d * (9*s)^d := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have htotal : d*(15*s)*(15*s)+m^t+1 ≤ 3*m^t := by
    have : 1 ≤ m^t := Nat.one_le_pow t m (by omega)
    omega
  have cost : 2^(2*t) * 4^t * (m*m) = 2^(6*t) * 2^20 := by
    rw [hm', show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^d * m^t by positivity)
  calc
    _ ≤ 3^d * m^t * (2 * (15*s)^d) := Nat.mul_le_mul_left _ near
    _ = 2 * (3^d * (15*s)^d) * m^t := by ring
    _ = 2 * 5^d * 4^t * ((9*s)^d * ((m+3)/4)^t) := by
      rw [hbase, ← hpow]; ring
    _ ≤ 2 * (4 * 3^d * 2^(2*t)) * 4^t *
        (100*(H*H)*((m*m)*((d*(15*s)*(15*s)+m^t+1)*r 5 N))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ logw)) count
    _ ≤ 2 * (4 * 3^d * 2^(2*t)) * 4^t *
        (100*(32*(u+1))*((m*m)*((3*m^t)*r 5 N))) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hH)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htotal))
    _ = 3^d * m^t * ((2 * 4 * 3 * 100 * 32) * (u+1) *
        (2^(2*t) * 4^t * (m*m)) * r 5 N) := by ring
    _ = _ := by rw [cost]; unfold K; ring

theorem shell {u N : ℕ} (hu : 16 ≤ u)
    (hlo : 2^(u^3) ≤ N) (hhi : N ≤ 2^((u+1)^3)) :
    ∃ t : ℕ, t ≤ u ∧ 5^(u^3) ≤ 3^(u^3)*2^(t^3) ∧
      (∀ j : ℕ, j < t → ¬ 5^(u^3) ≤ 3^(u^3)*2^(j^3)) ∧
      N ≤ K * (u+1) * 2^(6*t) * r 5 N := by
  obtain ⟨t,htu,hw,hmin,_⟩ := five_uniform hu hlo hhi
  refine ⟨t,htu,hw,hmin,?_⟩
  let d := 2*u*u*u / (t*t) + 1
  let m := 2^(t+10)
  have hut := shell_lower hw
  have ht : 0 < t := by omega
  have ratio8 : 2*u*u ≤ t*t*8 := by
    calc
      _ ≤ 2*(2*t)*(2*t) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hut) hut
      _ = _ := by ring
  have hd : d ≤ 8*u+1 := by
    apply Nat.succ_le_succ
    apply Nat.div_le_of_le_mul
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right u ratio8
  have hlow : 2*u*u*u ≤ t*t*d := by
    have a := Nat.div_add_mod (2*u*u*u) (t*t)
    have b := Nat.mod_lt (2*u*u*u) (Nat.mul_pos ht ht)
    unfold d
    rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨hd1,hd2⟩ := thresholds hu hd
  obtain ⟨s,hs,odd,_,fit,near⟩ := choose_odd_s (Nat.succ_pos _) (hd2.trans hlo)
  obtain ⟨H,hh,hH,Hb⟩ := width u hu
  have hm : 1 < m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : t+10 ≠ 0)
  have dom : d*(15*s)*(15*s) ≤ m^t :=
    inner_dominates (u:=u) (a:=t) (b:=u) (by omega) ht htu hut
      (Nat.le_of_eq (Nat.mul_comm _ _)) hlow hd1 hhi fit
  exact aggregate hs odd hm fit hh (hd.trans hH) (by omega) Hb rfl dom
    (ratio (by omega) htu hw rfl) near

#print axioms shell
end SharpShell
