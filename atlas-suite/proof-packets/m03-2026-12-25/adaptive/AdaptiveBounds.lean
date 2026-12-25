import AdaptiveR4
namespace M03.Adaptive
open Wave8Crowns
open Wave8Crowns.AdditiveCore
open Wave8Crowns.GowersU3InverseZ
open M03.WeightedR4
set_option maxHeartbeats 1000000

private def pow2 (n : Nat) : Nat := 2 ^ n

private def powN (b n : Nat) : Nat := b ^ n

private theorem powN_mono_exp {b m n : Nat} (hb : 1 ≤ b) (h : m ≤ n) : powN b m ≤ powN b n := by
  unfold powN; exact Nat.pow_le_pow_right hb h

private theorem powN_mono_base {a b n : Nat} (h : a ≤ b) : powN a n ≤ powN b n := by
  unfold powN; exact Nat.pow_le_pow_left h n

private theorem powN_mul_two (b n : Nat) : powN (2 * b) n = pow2 n * powN b n := by
  unfold powN pow2; exact Nat.mul_pow 2 b n

private theorem powN_succ (b n : Nat) : powN b n * b = powN b (n + 1) := rfl

private theorem powN_eq (b n : Nat) : powN b n = b ^ n := rfl

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)

private theorem pow2_def_pos (n : Nat) : 1 ≤ pow2 n := Nat.pow_pos (by decide : 0 < 2)

private theorem pow2_def_add (a b : Nat) : pow2 a * pow2 b = pow2 (a + b) := by
  unfold pow2; rw [← Nat.pow_add]

private theorem pow2_def_mul (a b : Nat) : (pow2 a) ^ b = pow2 (a * b) := by
  unfold pow2; rw [← Nat.pow_mul]

private theorem pow2_def_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  unfold pow2; exact Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem pow2_def_succ_add (n : Nat) : pow2 (n + 1) = pow2 n + pow2 n := by
  unfold pow2; rw [Nat.pow_succ, Nat.mul_two]

private theorem nat_mul_right_comm (a b c : Nat) : a * b * c = a * c * b := by
  rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]

private theorem nat_mul4_swap (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d, ← Nat.mul_assoc]

private theorem pow2_mul_pow_pow (a b c d k : Nat) :
    pow2 a * (pow2 b * powN d c) ^ k = pow2 (a + b * k) * powN d (c * k) := by
  unfold powN; rw [Nat.mul_pow, pow2_def_mul, ← Nat.pow_mul, ← Nat.mul_assoc, pow2_def_add]

private theorem pow2_mul_pair (a b c d e : Nat) :
    pow2 a * powN e b * (pow2 c * powN e d) = pow2 (a + c) * powN e (b + d) := by
  unfold powN; rw [nat_mul4_swap, pow2_def_add, ← Nat.pow_add]

private theorem pow2_le_pow2_mul {a b : Nat} (x : Nat) (hab : a ≤ b) : pow2 a * x ≤ pow2 b * x :=
  Nat.mul_le_mul_right x (pow2_def_mono hab)

private theorem pow2_mul_shift (a b x : Nat) : pow2 a * (pow2 b * x) = pow2 (a + b) * x := by
  rw [← Nat.mul_assoc, pow2_def_add]

private theorem nat_mul_re211 (m g : Nat) : m + 211 * m * (16 * g * g) = m * (1 + 211 * 16 * (g * g)) := by
  grind

private theorem nat_log2_mul_le (a b : Nat) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        have h := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        rw [← Nat.pow_add] at h
        have hexp : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
        rwa [hexp] at h
      by_cases hgt : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b)
      · have hle := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt)
          (Nat.log2_self_le (Nat.mul_ne_zero ha hb))
        omega
      · omega

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem nat_log2_pow_le (a k : Nat) : Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (nat_log2_mul_le (a ^ m) a) (by omega)

private theorem nat_log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have h1 : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr (Nat.le_refl _)
  have h2 : ¬ (k + 1 ≤ Nat.log2 (2 ^ k)) := by
    intro h
    have hle := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h) (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  omega

private theorem nat_log2_pow2_mul_pow_le {x a b d : Nat} (h : x ≤ pow2 a * powN d b) :
    Nat.log2 x ≤ a + b * (Nat.log2 d + 1) + 1 := by
  have h1 := nat_log2_mono h
  have h2 := nat_log2_mul_le (pow2 a) (powN d b)
  have hlogp : Nat.log2 (pow2 a) = a := nat_log2_two_pow a
  rw [hlogp] at h2
  have h3 : Nat.log2 (powN d b) ≤ b * (Nat.log2 d + 1) := nat_log2_pow_le d b
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_left h3 a) 1))

private theorem nat_log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  by_cases h0 : n = 0
  · rw [h0]; decide
  · have hpow : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ m ihm =>
        have hpos : 1 ≤ 2 ^ m := pow2_pos m
        rw [Nat.pow_succ, Nat.mul_two]; omega
    exact Nat.le_trans (hpow (Nat.log2 n)) (Nat.log2_self_le h0)

/-- Clean symbolic polynomial upper bounds on `gowersG`, `gowersKC`, `gowersScaleDiv`, and `gowersLogThreshold`! -/
private theorem gowers_constants_poly_bound (D₁ : Nat) (_hD₁ : 1 ≤ D₁) :
    gowersG (2 ^ 112 * D₁ ^ 21) ≤ pow2 56560 * powN D₁ 10080 ∧
    gowersKC D₁ ≤ pow2 56700 * powN D₁ 10101 ∧
    gowersScaleDiv D₁ ≤ pow2 113140 * powN D₁ 20160 := by
  let K_u3 := 2 ^ 112 * D₁ ^ 21
  have hKE : gowersKE K_u3 ≤ pow2 467 * powN D₁ 84 := by
    have heq : gowersKE K_u3 = pow2 467 * powN D₁ 84 := by
      unfold gowersKE; dsimp only [K_u3]
      change 524288 * (pow2 112 * powN D₁ 21) ^ 4 = pow2 467 * powN D₁ 84
      have h524 : (524288 : Nat) = pow2 19 := by unfold pow2; decide
      rw [h524, pow2_mul_pow_pow 19 112 21 D₁ 4,
        show 19 + 112 * 4 = 467 by decide, show 21 * 4 = 84 by decide]
    exact Nat.le_of_eq heq
  have hG : gowersG K_u3 ≤ pow2 56560 * powN D₁ 10080 := by
    have h1 : pow2 42 * (gowersKE K_u3) ^ 10 ≤ pow2 4712 * powN D₁ 840 := by
      have ha := Nat.mul_le_mul_left (pow2 42) (Nat.pow_le_pow_left hKE 10)
      rw [pow2_mul_pow_pow 42 467 84 D₁ 10,
        show 42 + 467 * 10 = 4712 by decide, show 84 * 10 = 840 by decide] at ha
      exact ha
    have h4864 : 4864 ≤ pow2 16 := by unfold pow2; decide
    have h2 := Nat.mul_le_mul h4864 (Nat.pow_le_pow_left h1 12)
    rw [pow2_mul_pow_pow 16 4712 840 D₁ 12,
      show 16 + 4712 * 12 = 56560 by decide, show 840 * 12 = 10080 by decide] at h2
    exact h2
  have hKC : gowersKC D₁ ≤ pow2 56700 * powN D₁ 10101 := by
    unfold gowersKC
    have h1 : 524288 * K_u3 = pow2 131 * powN D₁ 21 := by
      dsimp only [K_u3]
      change 524288 * (pow2 112 * powN D₁ 21) = pow2 131 * powN D₁ 21
      have h524 : (524288 : Nat) = pow2 19 := by unfold pow2; decide
      rw [h524, pow2_mul_shift 19 112 (powN D₁ 21), show 19 + 112 = 131 by decide]
    have h2 : 524288 * K_u3 * gowersG K_u3 ≤ pow2 56691 * powN D₁ 10101 := by
      have ha := Nat.mul_le_mul_left (524288 * K_u3) hG
      rw [h1, pow2_mul_pair 131 21 56560 10080 D₁,
        show 131 + 56560 = 56691 by decide, show 21 + 10080 = 10101 by decide] at ha
      rw [h1]; exact ha
    exact Nat.le_trans h2 (pow2_le_pow2_mul (powN D₁ 10101) (by decide : 56691 ≤ 56700))
  have hSD : gowersScaleDiv D₁ ≤ pow2 113140 * powN D₁ 20160 := by
    unfold gowersScaleDiv
    have h1 := Nat.mul_le_mul hG hG
    rw [pow2_mul_pair 56560 10080 56560 10080 D₁,
      show 56560 + 56560 = 113120 by decide, show 10080 + 10080 = 20160 by decide] at h1
    have h4 : 4096 * gowersG K_u3 * gowersG K_u3 = pow2 12 * (gowersG K_u3 * gowersG K_u3) := by
      have h4096 : (4096 : Nat) = pow2 12 := by unfold pow2; decide
      rw [h4096, Nat.mul_assoc]
    rw [h4]
    have h5 := Nat.mul_le_mul_left (pow2 12) h1
    rw [pow2_mul_shift 12 113120 (powN D₁ 20160), show 12 + 113120 = 113132 by decide] at h5
    exact Nat.le_trans h5 (pow2_le_pow2_mul (powN D₁ 20160) (by decide : 113132 ≤ 113140))
  exact ⟨hG, hKC, hSD⟩

private theorem lin_const_add_mul_le {a b c d : Nat} (hd : 1 ≤ d) (h : a + b ≤ c) :
    a + b * d ≤ c * d := by
  have hm := Nat.mul_le_mul_right d h
  rw [Nat.add_mul] at hm
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right a hd) (b * d)) hm



private theorem ratio_power (D : Nat) (hD : 2 ≤ D) :
    (D+1)^10101 ≤ 2^6061 * D^10101 := by
  have h3 : 3^10101 ≤ 2^16162 := by
    have h5 : 3^5 ≤ 2^8 := by decide
    have h := Nat.pow_le_pow_left h5 2020
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    change 3^10100 ≤ 2^16160 at h
    have hh := Nat.mul_le_mul h (by decide : 3 ≤ 2^2)
    rw [← Nat.pow_succ, ← Nat.pow_add] at hh
    exact hh
  have h1 := Nat.pow_le_pow_left (show 2*(D+1) ≤ 3*D by omega) 10101
  rw [Nat.mul_pow, Nat.mul_pow] at h1
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right (D^10101) h3)
  have he : (2:Nat)^16162 = 2^10101 * 2^6061 := by
    rw [← Nat.pow_add]
  rw [he, Nat.mul_assoc] at h2
  exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by decide))

private theorem inc_upper (D : Nat) (hD : 2 ≤ D) :
    inc D ≤ pow2 62763 * powN D 10101 := by
  have ⟨_, h, _⟩ := gowers_constants_poly_bound (D+1) (by omega)
  have hr := ratio_power D hD
  have h1 := Nat.mul_le_mul_left 4 h
  unfold inc
  change 4*gowersKC (D+1) ≤ _
  have h4 : (4:Nat) = pow2 2 := by decide
  rw [h4, pow2_mul_shift 2 56700] at h1
  have h2 := Nat.mul_le_mul_left (pow2 (2+56700)) hr
  change pow2 (2+56700) * powN (D+1) 10101 ≤ pow2 (2+56700) * (pow2 6061 * powN D 10101) at h2
  rw [pow2_mul_shift] at h2
  exact Nat.le_trans h1 h2

private theorem fuel_upper (d : Nat) (hd : 0 < d) :
    fuel d ≤ pow2 62765 * powN (d+1) 10099 := by
  let D := d+1
  let Q := pow2 62763 * powN D 10099
  have hD : 2 ≤ D := by omega
  have hQ : 1 ≤ Q := Nat.mul_pos (pow2_pos _) (Nat.pow_pos (by omega))
  have hinc := inc_upper D hD
  have hm : pow2 62763 * powN D 10101 = Q*D*D := by
    dsimp only [Q]
    unfold powN
    rw [show (10101:Nat) = 10099+1+1 by decide, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hm] at hinc
  have hcomp : Q*D*D ≤ (2*Q)*(D*d) := by
    have h := Nat.mul_le_mul_left (Q*D) (show D ≤ 2*d by omega)
    grind
  have hp : 0 < D*d := Nat.mul_pos (by omega) hd
  have hf : inc D / (D*d) ≤ 2*Q := by
    apply (Nat.div_le_iff_le_mul_add_pred hp).mpr
    have h := Nat.le_trans hinc hcomp
    rw [Nat.mul_comm (D*d) (2*Q)]
    exact Nat.le_trans h (Nat.le_add_right _ _)
  unfold fuel
  change inc D / (D*d) + 1 ≤ _
  have hh : inc D / (D*d) + 1 ≤ 4*Q := by omega
  have he : 4*Q = pow2 62765 * powN (d+1) 10099 := by
    dsimp only [Q,D]; rw [show (4:Nat) = pow2 2 by decide, pow2_mul_shift]
  rwa [he] at hh

private theorem log_costs (D : Nat) (hD : 1 ≤ D) :
    baseCost D ≤ pow2 18 * (Nat.log2 D+1) ∧ stepCost D ≤ pow2 18 * (Nat.log2 D+1) := by
  let L := Nat.log2 D+1
  have hLp : 1 ≤ L := by omega
  have hlog : Nat.log2 (D+1)+1 ≤ 2*L := by
    have h1 := nat_log2_mono (show D+1 ≤ 2*D by omega)
    have h2 := nat_log2_mul_le 2 D
    have hlog2 : Nat.log2 2 = 1 := by decide
    rw [hlog2] at h2
    by_cases h : D=1
    · subst D; decide
    · have hx : 1 ≤ Nat.log2 D := (Nat.le_log2 (by omega)).mpr (by omega)
      omega
  have ⟨_, hKC, hSD⟩ := gowers_constants_poly_bound (D+1) (by omega)
  have hkc : Nat.log2 (2^64*gowersKC (D+1))+2 ≤ pow2 18*L := by
    have h1 := Nat.mul_le_mul_left (pow2 64) hKC
    rw [pow2_mul_shift] at h1
    have ht := nat_log2_pow2_mul_pow_le h1
    have hm := Nat.mul_le_mul_left 10101 hlog
    have h2 : Nat.log2 (2^64*gowersKC (D+1))+2 ≤ 56767+20202*L := by
      change Nat.log2 (2^64*gowersKC (D+1)) ≤ 64+56700+10101*(Nat.log2 (D+1)+1)+1 at ht
      omega
    exact Nat.le_trans h2 (lin_const_add_mul_le hLp (by unfold pow2; decide))
  have hs : Nat.log2 (gowersScaleDiv (D+1)) ≤ 113141+40320*L := by
    have ht := nat_log2_pow2_mul_pow_le (a := 113140) (b := 20160) hSD
    have hm := Nat.mul_le_mul_left 20160 hlog
    have h0 : Nat.log2 (gowersScaleDiv (D+1)) ≤ 113140+20160*(Nat.log2 (D+1)+1)+1 := ht
    have hm' : 20160*(Nat.log2 (D+1)+1) ≤ 40320*L := by
      rw [← Nat.mul_assoc] at hm
      exact hm
    have h2 := Nat.add_le_add_right (Nat.add_le_add_left hm' 113140) 1
    have he : 113140+40320*L+1 = 113141+40320*L := by
      generalize 40320*L = x; omega
    rw [he] at h2
    exact Nat.le_trans h0 h2
  have hstep : stepCost D ≤ pow2 18 * L := by
    unfold stepCost
    have h1 := nat_log2_mul_le 2 (gowersScaleDiv (D+1))
    have h2 : Nat.log2 2 = 1 := by decide
    rw [h2] at h1
    have h3 : Nat.log2 (2*gowersScaleDiv (D+1))+2 ≤ 113145+40320*L := by omega
    exact Nat.le_trans h3 (lin_const_add_mul_le hLp (by unfold pow2; decide))
  have hbase : baseCost D ≤ pow2 18 * L := by
    unfold baseCost gowersLogThreshold
    have h1 := nat_log2_mul_le (gowersScaleDiv (D+1)) (Nat.log2 (2^64*gowersKC (D+1))+2)
    have h2 := nat_log2_mono hkc
    have h3 := nat_log2_mul_le (pow2 18) L
    rw [show Nat.log2 (pow2 18) = 18 from nat_log2_two_pow 18] at h3
    have h4 := nat_log2_le_self L
    have h5 : Nat.log2 (gowersScaleDiv (D+1) * (Nat.log2 (2^64*gowersKC (D+1))+2))+5 ≤ 113166+40321*L := by omega
    exact Nat.le_trans h5 (lin_const_add_mul_le hLp (by unfold pow2; decide))
  exact ⟨hbase,hstep⟩

def envelope (D : Nat) := pow2 62784 * (powN D 10099 * (Nat.log2 D+1))
private theorem stage_upper (d : Nat) (hd : 0 < d) :
    baseCost (d+1) + fuel d * stepCost (d+1) ≤ envelope (d+1) := by
  let D := d+1
  let L := Nat.log2 D+1
  have hf := fuel_upper d hd
  have ⟨hb,hs⟩ := log_costs D (by omega)
  have h1 := Nat.mul_le_mul hf hs
  change fuel d * stepCost D ≤ (pow2 62765 * powN D 10099)*(pow2 18*L) at h1
  have h2 : (pow2 62765 * powN D 10099)*(pow2 18*L) = pow2 62783*(powN D 10099*L) := by
    rw [nat_mul4_swap, pow2_def_add]
  rw [h2] at h1
  have h3 : baseCost D ≤ pow2 62783*(powN D 10099*L) := by
    apply Nat.le_trans hb
    apply Nat.mul_le_mul (pow2_def_mono (by decide))
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have h4 := Nat.add_le_add h3 h1
  unfold envelope
  rw [pow2_def_succ_add 62783, Nat.add_mul]
  exact h4

private theorem env_mono {a b : Nat} (h : a ≤ b) : envelope a ≤ envelope b := by
  unfold envelope
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (powN_mono_base h) (Nat.add_le_add_right (nat_log2_mono h) 1))

private theorem budget_uniform (m D : Nat) (h : m ≤ D) :
    budget m ≤ 1+m*envelope D := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [budget]
    | succ m =>
      cases m with
      | zero => simp [budget]
      | succ d =>
        have hb := ih (d+1) (by omega) (by omega)
        have hs := Nat.le_trans (stage_upper (d+1) (by omega)) (env_mono h)
        change budget (d+1) + baseCost (d+2) + fuel (d+1)*stepCost (d+2) ≤ 1+(d+2)*envelope D
        have he : (d+2)*envelope D = (d+1)*envelope D + envelope D := by
          rw [show d+2 = (d+1)+1 by omega, Nat.add_mul, Nat.one_mul]
        change baseCost (d+2)+fuel (d+1)*stepCost (d+2) ≤ envelope D at hs
        omega

theorem budget_log_bound (D : Nat) (hD : 0 < D) :
    budget D ≤ pow2 62785 * (D^10100 * (Nat.log2 D+1)) := by
  have h := budget_uniform D D (Nat.le_refl _)
  have he : D*envelope D = pow2 62784*(D^10100*(Nat.log2 D+1)) := by
    unfold envelope powN
    rw [show D^10100 = D^10099*D from Nat.pow_succ D 10099]
    generalize pow2 62784 = X
    generalize D^10099 = Y
    generalize Nat.log2 D+1 = Z
    ac_rfl
  rw [he] at h
  have hp : 1 ≤ pow2 62784*(D^10100*(Nat.log2 D+1)) :=
    Nat.mul_pos (pow2_pos _) (Nat.mul_pos (Nat.pow_pos hD) (Nat.succ_pos _))
  rw [pow2_def_succ_add 62784, Nat.add_mul]
  omega

theorem r4_adaptive_log (N : Nat) (A : List Nat) (hN : 2 ≤ N)
    (hA : isFourAPFreeZ N A) (ha : 0 < A.length) :
    let D := N / A.length + 1
    Nat.log2 (Nat.log2 N) ≤ 2^62785 * (D^10100 * (Nat.log2 D+1)) := by
  exact Nat.le_trans (r4_adaptive N A hN hA ha) (budget_log_bound _ (Nat.succ_pos _))

private theorem log_succ_le (D : Nat) (hD : 0 < D) : Nat.log2 D+1 ≤ D := by
  have h : ∀ k : Nat, k+1 ≤ 2^k := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  exact Nat.le_trans (h _) (Nat.log2_self_le (Nat.ne_of_gt hD))

theorem r4_adaptive_power (N : Nat) (A : List Nat) (hN : 2 ≤ N)
    (hA : isFourAPFreeZ N A) (ha : 0 < A.length) :
    Nat.log2 (Nat.log2 N) ≤ 2^62785 * (N / A.length + 1)^10101 := by
  let D := N/A.length+1
  have h := r4_adaptive_log N A hN hA ha
  have h1 := Nat.mul_le_mul_left (D^10100) (log_succ_le D (Nat.succ_pos _))
  have h2 := Nat.mul_le_mul_left (2^62785) h1
  rw [← Nat.pow_succ] at h2
  exact Nat.le_trans h h2

#print axioms ratio_power
#print axioms fuel_upper
#print axioms budget_log_bound
#print axioms r4_adaptive_log
#print axioms r4_adaptive_power
end M03.Adaptive
