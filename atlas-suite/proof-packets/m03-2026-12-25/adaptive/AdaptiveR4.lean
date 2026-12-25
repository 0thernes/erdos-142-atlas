import WeightedR4
namespace M03.Adaptive
open Wave8Crowns
open Wave8Crowns.AdditiveCore
open Wave8Crowns.BohrSets
open Wave8Crowns.GowersU3InverseZ
open M03.WeightedR4
set_option maxHeartbeats 1000000
def density (a N : Nat) (hn : 0 < N) : QRat := QRat.mkPos a N hn
def target (D inc k : Nat) (hD : 0 < D) (hi : 0 < inc) : QRat :=
  QRat.mkPos 1 D hD + QRat.mkPos k inc hi
def inc (D : Nat) := 4 * gowersKC (D+1)
def fuel (d : Nat) := inc (d+1) / ((d+1)*d) + 1
def baseCost (D : Nat) := Nat.log2 (gowersLogThreshold (D+1)) + 5
def stepCost (D : Nat) := Nat.log2 (2*gowersScaleDiv (D+1)) + 2
def budget : Nat → Nat
  | 0 => 1
  | 1 => 1
  | d+2 => budget (d+1) + baseCost (d+2) + fuel (d+1) * stepCost (d+2)

private theorem gpos (k : Nat) (hk : 0 < k) : 0 < gowersG k :=
  Nat.mul_pos (by decide : 0 < 4864)
    (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
      (Nat.pow_pos (Nat.mul_pos (by decide : 0 < 524288) (Nat.pow_pos hk)))))
private theorem inc_pos (D : Nat) : 0 < inc D := by
  unfold inc gowersKC
  have h : 0 < 2^112 * (D+1)^21 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) h) (gpos _ h))

private theorem sd_pos (D : Nat) : 0 < gowersScaleDiv (D+1) := by
  unfold gowersScaleDiv
  have h : 0 < 2^112 * (D+1)^21 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  exact Nat.mul_pos (Nat.mul_pos (by decide) (gpos _ h)) (gpos _ h)
private theorem target_start {D i N a : Nat} (hD : 0 < D) (hi : 0 < i)
    (hN : 0 < N) (ha : N ≤ D*a) :
    target D i 0 hD hi ≤ density a N hN := by
  unfold target density
  change (1 * (i : Int) + 0 * (D : Int)) * (N : Int) ≤ (a : Int) * ((D*i : Nat) : Int)
  simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.natCast_mul]
  have h : (N : Int) ≤ (a : Int) * (D : Int) := by
    rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr (by rwa [Nat.mul_comm])
  have hh := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg i)
  grind
  
private theorem target_increases {D i k : Nat} (hD : 0 < D) (hi : 0 < i) :
    target D i (k+1) hD hi ≈q target D i k hD hi + QRat.mkPos 1 i hi := by
  unfold target
  apply QRat.eqv_trans _ (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
  apply QRat.eqv_add_congr (QRat.eqv_refl _)
  unfold QRat.eqv QRat.mkPos
  change ((k+1 : Nat) : Int) * ((i*i : Nat) : Int) =
    ((k : Int) * (i : Int) + 1 * (i : Int)) * (i : Int)
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.add_mul, Int.mul_assoc]

private theorem target_initial_le {D i k : Nat} (hD : 0 < D) (hi : 0 < i) :
    QRat.mkPos 1 D hD ≤ target D i k hD hi := by
  unfold target
  apply QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
  exact QRat.add_le_add (QRat.le_refl _) (by
    change (0 : Int)*(i : Int) ≤ (k : Int)*1; simp)

theorem fuel_crosses (d : Nat) (hd : 0 < d) :
    inc (d+1) ≤ fuel d * ((d+1)*d) := by
  unfold fuel
  have hp : 0 < (d+1)*d := Nat.mul_pos (by omega) hd
  have h := Nat.div_add_mod (inc (d+1)) ((d+1)*d)
  have hm := Nat.mod_lt (inc (d+1)) hp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (inc (d+1) / ((d+1)*d))] 
  omega

private theorem terminal_fraction (d i k : Nat) (hd : 0 < d) (hi : 0 < i)
    (h : i ≤ k*((d+1)*d)) :
    QRat.mkPos 1 d hd ≤ target (d+1) i k (by omega) hi := by
  unfold target
  change (1 : Int) * (((d+1)*i : Nat) : Int) ≤
    (1 * (i : Int) + (k : Int) * ((d+1 : Nat) : Int)) * (d : Int)
  have hc : (i : Int) ≤ (k : Int) * (((d+1 : Nat) : Int)*(d : Int)) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h
  simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul, Int.one_mul, Int.add_mul] at *
  grind

private theorem target_end (d : Nat) (hd : 0 < d) :
    QRat.mkPos 1 d hd ≤ target (d+1) (inc (d+1)) (fuel d) (by omega) (inc_pos _) :=
  terminal_fraction d _ _ hd (inc_pos _) (fuel_crosses d hd)
private theorem threshold_to_density {d N a : Nat} (hd : 0 < d) (hN : 0 < N)
    (h : QRat.mkPos 1 d hd ≤ density a N hN) : N ≤ d*a := by
  change (1 : Int)*(N : Int) ≤ (a : Int)*(d : Int) at h
  rw [Int.one_mul, Int.mul_comm] at h
  rw [← Int.natCast_mul] at h; exact Int.ofNat_le.mp h

private theorem log_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)
private theorem log_mul (a b : Nat) :
    Nat.log2 (a*b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_log2_self (n := a)) (Nat.lt_log2_self (n := b))
      rw [← Nat.pow_add] at h
      by_cases hh : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a*b)
      ·
        have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (show Nat.log2 a+1+(Nat.log2 b+1) ≤ Nat.log2 (a*b) by omega)
        have hle := Nat.le_trans hp (Nat.log2_self_le (Nat.mul_ne_zero ha hb))
        omega
      · omega
private theorem log_pow2 (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have h1 : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr (Nat.le_refl _)
  have h2 : ¬ (k+1 ≤ Nat.log2 (2^k)) := by
    intro h
    have hle := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h) (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    have hlt : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  omega

private theorem scale_cost (D N : Nat) (h : gowersLogThreshold (D+1) ≤ Nat.log2 N) :
    Nat.log2 (Nat.log2 N) ≤
      Nat.log2 (Nat.log2 (2^(Nat.log2 N / gowersScaleDiv (D+1)))) + stepCost D := by
  let s := gowersScaleDiv (D+1)
  let m := Nat.log2 N / s
  have hs : 0 < s := sd_pos D
  have hsle : s ≤ gowersLogThreshold (D+1) := by
    unfold gowersLogThreshold
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hrem := Nat.div_add_mod (Nat.log2 N) s
  have hmod := Nat.mod_lt (Nat.log2 N) hs
  have hb : Nat.log2 N ≤ (2*s)*m := by
    have h1 : Nat.log2 N < (m+1)*s := by
      change s*m + Nat.log2 N % s = Nat.log2 N at hrem
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m]
      omega
    have h2 := Nat.mul_le_mul_right s (show m+1 ≤ 2*m by omega)
    rw [Nat.mul_right_comm 2 m s] at h2
    omega
  have h1 := log_mono hb
  have h2 := log_mul (2*s) m
  unfold stepCost
  change Nat.log2 (Nat.log2 N) ≤ Nat.log2 (Nat.log2 (2^m)) + (Nat.log2 (2*s)+2)
  rw [log_pow2]
  omega

private theorem full_density {N : Nat} {A : List Nat} (hN : 2 ≤ N)
    (hA : isFourAPFreeZ N A) (hNleA : N ≤ A.length) :
    Nat.log2 (Nat.log2 N) ≤ 1 := by
  by_cases hN4 : N < 4
  · have : Nat.log2 N ≤ 1 := by
      by_cases h2 : N = 2
      · rw [h2]; decide
      · have : N = 3 := by omega
        rw [this]; decide
    exact Nat.le_trans (log_mono this) (by decide)
  · exfalso
    have hall : ∀ x < N, x ∈ A := by
      intro x hx; apply Classical.byContradiction; intro hnot
      have hsub : ∀ a ∈ A, a ∈ (List.range N).filter (fun z => decide (z ≠ x)) := fun a ha =>
        List.mem_filter.mpr ⟨List.mem_range.mpr (hA.2.1 a ha), decide_eq_true (fun h => hnot (h ▸ ha))⟩
      have hle := length_le_of_inj_into id hA.1 hsub (fun _ _ _ _ h => h)
      have hflt : ((List.range N).filter (fun z => decide (z ≠ x))).length < N := by
        have hgen : ∀ l : List Nat, l.Nodup → x ∈ l → (l.filter (fun z => decide (z ≠ x))).length < l.length := by
          intro l; induction l with
          | nil => intro _ hm; simp at hm
          | cons u us ih =>
            intro hnd hm; have ⟨hnu, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.filter_cons, List.length_cons]
            by_cases hux : u = x
            · subst hux; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
              have := List.length_filter_le (fun z => decide (¬z = u)) us; omega
            · have hm' : x ∈ us := by simp only [List.mem_cons] at hm; rcases hm with rfl | h; exact absurd rfl hux; exact h
              have hd := decide_eq_true hux
              rw [hd]; simp only [ite_true, List.length_cons]; have := ih hnd' hm'; omega
        have h := hgen (List.range N) List.nodup_range (List.mem_range.mpr hx)
        rwa [List.length_range] at h
      omega
    exact hA.2.2 0 1 (by decide) (hall 0 (by omega)) (hall 1 (by omega)) (hall 2 (by omega)) (hall 3 (by omega))

theorem adaptive_bound (D : Nat) (hD : 0 < D) :
    ∀ N A, 2 ≤ N → isFourAPFreeZ N A → 0 < A.length → N ≤ D*A.length →
      Nat.log2 (Nat.log2 N) ≤ budget D := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    by_cases he : D = 1
    · subst D; intro N A hN hA ha hd
      exact full_density hN hA (by simpa using hd)
    · cases D with
      | zero => omega
      | succ d =>
        have hd : 0 < d := by omega
        have hp := inc_pos (d+1)
        have hind : ∀ f k N (A : List Nat), k+f=fuel d → (hN : 2 ≤ N) →
            isFourAPFreeZ N A → 0 < A.length →
            target (d+1) (inc (d+1)) k (by omega) hp ≤ density A.length N (by omega) →
            Nat.log2 (Nat.log2 N) ≤ budget d + baseCost (d+1) + f * stepCost (d+1) := by
          intro f; induction f with
          | zero =>
            intro k N A hk hN hA ha ht
            have hk' : k = fuel d := by omega
            subst k
            have hden := threshold_to_density hd (by omega : 0 < N) (QRat.le_trans (target_end d hd) ht)
            have h := ih d (by omega) hd N A hN hA ha hden
            omega
          | succ f rec =>
            intro k N A hk hN hA ha ht
            by_cases hs : N < 32 ∨ Nat.log2 N < gowersLogThreshold (d+2)
            · rcases hs with hn | hl
              · have h1 := log_mono (show N ≤ 32 by omega)
                have h2 := log_mono h1
                have he : Nat.log2 (Nat.log2 32) = 2 := by decide
                rw [he] at h2
                unfold baseCost; omega
              · have h := log_mono (Nat.le_of_lt hl)
                change Nat.log2 (Nat.log2 N) ≤ Nat.log2 (gowersLogThreshold (d+2)) at h
                have he : baseCost (d+1) = Nat.log2 (gowersLogThreshold (d+2)) + 5 := rfl
                omega
            · have hN32 : 32 ≤ N := by omega
              have hlarge : gowersLogThreshold (d+2) ≤ Nat.log2 N := by omega
              have hDens := threshold_to_density (by omega : 0 < d+1) (by omega : 0 < N)
                (QRat.le_trans (target_initial_le (D := d+1) (i := inc (d+1)) (k := k) (by omega) hp) ht)
              obtain ⟨A', hL, hA', ha', hstep⟩ := gowers_1998_density_increment
                (D₀ := d+1) (by omega) hN32 hA ha hDens hlarge
              let L := 2^(Nat.log2 N / gowersScaleDiv (d+2))
              have hLp : 0 < L := Nat.pow_pos (by decide)
              have hnext : target (d+1) (inc (d+1)) (k+1) (by omega) hp ≤ density A'.length L hLp := by
                apply QRat.le_of_eqv_left (target_increases (by omega) hp)
                exact QRat.le_trans (QRat.add_le_add ht (QRat.le_refl _)) hstep
              have hr := rec (k+1) L A' (by omega) hL hA' ha' hnext
              have hc := scale_cost (d+1) N hlarge
              change Nat.log2 (Nat.log2 N) ≤ Nat.log2 (Nat.log2 L)+stepCost (d+1) at hc
              rw [Nat.add_mul, Nat.one_mul]
              omega
        intro N A hN hA ha hden
        have h := hind (fuel d) 0 N A (by omega) hN hA ha (target_start (by omega) hp (by omega) hden)
        have heq : budget (d+1) = budget d + baseCost (d+1) + fuel d * stepCost (d+1) := by
          cases d with
          | zero => omega
          | succ d => rfl
        rwa [heq]

theorem r4_adaptive (N : Nat) (A : List Nat) (hN : 2 ≤ N)
    (hA : isFourAPFreeZ N A) (ha : 0 < A.length) :
    Nat.log2 (Nat.log2 N) ≤ budget (N / A.length + 1) := by
  apply adaptive_bound _ (Nat.succ_pos _) N A hN hA ha
  have h := Nat.div_add_mod N A.length
  have hm := Nat.mod_lt N ha
  change N ≤ (N / A.length + 1) * A.length
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / A.length)]
  omega

#print axioms fuel_crosses
#print axioms adaptive_bound
#print axioms r4_adaptive
end M03.Adaptive
