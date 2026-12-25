/- Integer benchmark balanced deficit adapted from Wave8Crowns.GowersU3InverseZ,
Alexander Stephen Donahue, Apache-2.0. Only the square mass and final budget change. -/
import DensityWeights
namespace M03.Weighted
open Wave8Crowns Wave8Crowns.AdditiveCore Wave8Crowns.BertrandPrimes
open Wave8Crowns.RationalFourier Wave8Crowns.RationalDFT Wave8Crowns.BohrSets
open Wave8Crowns.FourierHelpers Wave8Crowns.BSGAndRuzsaModel
open Wave8Crowns.GowersU3InverseZ Wave8Crowns.Gowers1998R4Z
private theorem mass_nat_mul (a b : Nat) : QRat.ofNat a*QRat.ofNat b ≈q QRat.ofNat (a*b) := by
  unfold QRat.eqv QRat.ofNat
  change ((a:Int)*(b:Int))*1 = ((a*b:Nat):Int)*((1*1:Nat):Int)
  simp [Int.natCast_mul]
private theorem mass_zero_mul_eqv (a : QRat) : a*QRat.zero ≈q QRat.zero := by
  unfold QRat.eqv QRat.zero
  change (a.num*0)*1 = 0*((a.den*1:Nat):Int)
  simp
private theorem mass_nonneg_mul {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b) : QRat.zero ≤ a*b := by
  change (0:Int)*(a.den:Int)≤a.num*1 at ha
  change (0:Int)*(b.den:Int)≤b.num*1 at hb
  change (0:Int)*((a.den*b.den:Nat):Int)≤(a.num*b.num)*1
  have h := Int.mul_nonneg (by omega : 0≤a.num) (by omega : 0≤b.num)
  omega
theorem four_ap_free_weighted_u3 {N P : Nat} {A : List Nat}
    (hN32 : 32 ≤ N) (hA : isFourAPFreeZ N A) (hApos : 0 < A.length)
    (hP_prime : IsPrimeNat P) (hP_gt : 4 * N < P) (hP_le : P ≤ 8 * N)
    (hN_large : 64 * (N / A.length + 1) ^ 4 ≤ N) :
    let D := N / A.length + 1
    let α := QRat.mkPos (A.length : Int) N (by omega)
    let f : Nat → QRat := fun x => (if x ∈ A then QRat.one else QRat.zero) - α * (if x < N then QRat.one else QRat.zero)
    (∀ x, x < P → qAbs (f x) ≤ QRat.one) ∧
    (∀ x, N ≤ x → x < P → f x ≈q QRat.zero) ∧
    (rSum (List.range P) f ≈q QRat.zero) ∧
    QRat.ofNat (P * P * P * P) ≤ QRat.ofNat (2 ^ 112 * D ^ 21) * U3Raw P f := by
  dsimp only
  let D := N / A.length + 1
  let α := QRat.mkPos (A.length : Int) N (by omega)
  let indA : Nat → QRat := fun x => if x ∈ A then QRat.one else QRat.zero
  let indI : Nat → QRat := fun x => if x < N then QRat.one else QRat.zero
  let αI : Nat → QRat := fun x => α * indI x
  let f : Nat → QRat := fun x => indA x - αI x
  have hAleN : A.length ≤ N := by
    have h := length_le_of_inj_into (l₁ := A) (l₂ := List.range N) id hA.1
      (fun a ha => List.mem_range.mpr (hA.2.1 a ha)) (fun _ _ _ _ h => h)
    rwa [List.length_range] at h
  have hα_nn : QRat.zero ≤ α := by
    unfold α QRat.mkPos QRat.zero; change (0 : Int) * (N : Int) ≤ (A.length : Int) * 1; simp
  have hα_le1 : α ≤ QRat.one := by
    unfold α QRat.mkPos QRat.one; change (A.length : Int) * 1 ≤ 1 * (N : Int); omega
  have hD_pos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hN_le_DA : N ≤ D * A.length := by
    dsimp only [D]
    have hd := Nat.div_add_mod N A.length
    have hm := Nat.mod_lt N hApos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / A.length) A.length]
    grind
  have hα_lb : QRat.one ≤ QRat.ofNat D * α := by
    unfold α QRat.mkPos QRat.ofNat QRat.one
    change 1 * ((1 * N : Nat) : Int) ≤ ((D : Int) * (A.length : Int)) * 1
    simp only [Int.natCast_mul, Int.natCast_one]
    have h := Int.ofNat_le.mpr hN_le_DA
    simp only [Int.natCast_mul] at h; omega
  have hf_bd : ∀ x, x < P → qAbs (f x) ≤ QRat.one := by
    intro x _
    apply qAbs_le_iff.mpr
    dsimp only [f, indA, αI, indI]
    by_cases hxa : x ∈ A
    · have hxn : x < N := hA.2.1 x hxa
      simp only [hxa, hxn, ite_true]
      have h1 : α * QRat.one ≈q α := QRat.mul_one_eqv α
      constructor
      · have h0 : QRat.zero ≤ QRat.one - α := by
          unfold α QRat.mkPos QRat.one QRat.zero
          change (0 : Int) * ((1 * N : Nat) : Int) ≤ (1 * (N : Int) - (A.length : Int) * 1) * 1; omega
        exact QRat.le_of_eqv_right (QRat.le_trans (by decide : -QRat.one ≤ QRat.zero) h0)
          (QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.eqv_symm h1))
      · have h2 : QRat.one - α ≤ QRat.one := by
          unfold α QRat.mkPos QRat.one
          change (1 * (N : Int) - (A.length : Int) * 1) * 1 ≤ 1 * ((1 * N : Nat) : Int); omega
        exact QRat.le_of_eqv_left (QRat.eqv_sub_congr (QRat.eqv_refl _) h1) h2
    · by_cases hxn : x < N
      · simp only [hxa, hxn, ite_true, ite_false]
        have h1 : QRat.zero - α * QRat.one ≈q -α := by
          unfold α QRat.mkPos QRat.zero QRat.one QRat.eqv
          change (0 * ((N * 1 : Nat) : Int) - ((A.length : Int) * 1) * 1) * (N : Int) =
            (-(A.length : Int)) * ((1 * (N * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        constructor
        · have : -QRat.one ≤ -α := by
            unfold α QRat.mkPos QRat.one; change (-1 : Int) * (N : Int) ≤ (-(A.length : Int)) * 1; omega
          exact QRat.le_of_eqv_right this (QRat.eqv_symm h1)
        · have : -α ≤ QRat.one := by
            unfold α QRat.mkPos QRat.one; change (-(A.length : Int)) * 1 ≤ 1 * (N : Int); omega
          exact QRat.le_of_eqv_left h1 this
      · simp only [hxa, hxn, ite_false]
        have hz : QRat.zero - α * QRat.zero ≈q QRat.zero := by
          unfold α QRat.mkPos QRat.zero QRat.eqv
          change (0 * ((N * 1 : Nat) : Int) - ((A.length : Int) * 0) * 1) * 1 = 0 * ((1 * (N * 1) : Nat) : Int); grind
        exact ⟨QRat.le_of_eqv_right (by decide) (QRat.eqv_symm hz), QRat.le_of_eqv_left hz (by decide)⟩
  have hf_ext : ∀ x, N ≤ x → x < P → f x ≈q QRat.zero := by
    intro x hxN _
    have hna : x ∉ A := fun hm => by have := hA.2.1 x hm; omega
    have hni : ¬ x < N := by omega
    dsimp only [f, indA, αI, indI]; simp only [hna, hni, ite_false]
    unfold α QRat.mkPos QRat.zero QRat.eqv
    change (0 * ((N * 1 : Nat) : Int) - ((A.length : Int) * 0) * 1) * 1 = 0 * ((1 * (N * 1) : Nat) : Int); grind
  have hA_sum : rSum (List.range P) indA ≈q QRat.ofNat A.length := by
    have hgen : ∀ l : List Nat, rSum l indA ≈q QRat.ofNat (l.filter (fun x => decide (x ∈ A))).length := by
      intro l; induction l with
      | nil => simp [rSum, QRat.ofNat]; decide
      | cons x xs ih =>
        simp only [rSum, List.filter_cons, indA]
        by_cases hm : x ∈ A
        · simp only [hm, decide_true, ite_true, List.length_cons]
          have hadd := QRat.eqv_add_congr (QRat.eqv_refl QRat.one) ih
          have hstep : QRat.one + QRat.ofNat (xs.filter (fun y => decide (y ∈ A))).length ≈q
              QRat.ofNat ((xs.filter (fun y => decide (y ∈ A))).length + 1) := by
            unfold QRat.eqv QRat.one QRat.ofNat
            change (1 * 1 + ((xs.filter (fun y => decide (y ∈ A))).length : Int) * 1) * 1 =
              ((((xs.filter (fun y => decide (y ∈ A))).length + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
            simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
          exact QRat.eqv_trans hadd hstep
        · simp only [hm, decide_false, ite_false]
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
    have hlen : ((List.range P).filter (fun x => decide (x ∈ A))).length = A.length := by
      have hle1 := length_le_of_inj_into (l₁ := (List.range P).filter (fun x => decide (x ∈ A))) (l₂ := A)
        id (List.Pairwise.filter _ List.nodup_range)
        (fun x hx => by simpa using (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
      have hle2 := length_le_of_inj_into (l₁ := A) (l₂ := (List.range P).filter (fun x => decide (x ∈ A)))
        id hA.1 (fun x hx => by
          rw [List.mem_filter, List.mem_range]
          have hlt := hA.2.1 x hx; exact ⟨Nat.lt_trans hlt (by omega : N < P), by simpa using hx⟩) (fun _ _ _ _ h => h)
      omega
    rw [← hlen]; exact hgen (List.range P)
  have hI_sum : rSum (List.range P) αI ≈q QRat.ofNat A.length := by
    have hpull := rSum_mul_left (List.range P) α indI
    have hcnt : rSum (List.range P) indI ≈q QRat.ofNat N := by
      have hgen : ∀ l : List Nat, rSum l indI ≈q QRat.ofNat (l.filter (fun x => decide (x < N))).length := by
        intro l; induction l with
        | nil => simp [rSum, QRat.ofNat]; decide
        | cons x xs ih =>
          simp only [rSum, List.filter_cons, indI]
          by_cases hm : x < N
          · simp only [hm, decide_true, ite_true, List.length_cons]
            have hadd := QRat.eqv_add_congr (QRat.eqv_refl QRat.one) ih
            have hstep : QRat.one + QRat.ofNat (xs.filter (fun y => decide (y < N))).length ≈q
                QRat.ofNat ((xs.filter (fun y => decide (y < N))).length + 1) := by
              unfold QRat.eqv QRat.one QRat.ofNat
              change (1 * 1 + ((xs.filter (fun y => decide (y < N))).length : Int) * 1) * 1 =
                ((((xs.filter (fun y => decide (y < N))).length + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
              simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
            exact QRat.eqv_trans hadd hstep
          · simp only [hm, decide_false, ite_false]
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
      have hlen : ((List.range P).filter (fun x => decide (x < N))).length = N := by
        have hle1 := length_le_of_inj_into (l₁ := (List.range P).filter (fun x => decide (x < N))) (l₂ := List.range N)
          id (List.Pairwise.filter _ List.nodup_range)
          (fun x hx => List.mem_range.mpr (by simpa using (List.mem_filter.mp hx).2)) (fun _ _ _ _ h => h)
        have hle2 := length_le_of_inj_into (l₁ := List.range N) (l₂ := (List.range P).filter (fun x => decide (x < N)))
          id List.nodup_range (fun x hx => by
            rw [List.mem_filter, List.mem_range]
            have hlt := List.mem_range.mp hx; exact ⟨Nat.lt_trans hlt (by omega : N < P), by simpa using hlt⟩) (fun _ _ _ _ h => h)
        rw [List.length_range] at hle1 hle2; omega
      rw [← hlen]; exact hgen (List.range P)
    have hmul := QRat.eqv_mul_congr (QRat.eqv_refl α) hcnt
    have hcan : α * QRat.ofNat N ≈q QRat.ofNat A.length := by
      unfold α QRat.mkPos QRat.ofNat QRat.eqv
      change ((A.length : Int) * (N : Int)) * 1 = (A.length : Int) * ((N * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans hpull (QRat.eqv_trans hmul hcan)
  have hf_mean : rSum (List.range P) f ≈q QRat.zero := by
    have h1 := rSum_sub (List.range P) indA αI
    exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_sub_congr hA_sum hI_sum) (QRat.sub_self_eqv _))
  refine ⟨hf_bd, hf_ext, hf_mean, ?_⟩
  -- Now prove the `U³` lower bound!
  -- 1. Unwrapped 4-AP count on `indA`: `slopeForm P 0 1 2 3 indA indA indA indA ≤ QRat.ofNat A.length`.
  have hcountA : slopeForm P 0 1 2 3 indA indA indA indA ≤ QRat.ofNat A.length := by
    have hterm : ∀ x ∈ List.range P,
        rSum (List.range P) (fun d => indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) *
          indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P)) ≤ indA x := by
      intro x hx
      have hxlt := List.mem_range.mp hx
      have honly0 : ∀ d ∈ List.range P,
          indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) *
          indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P) ≤ if d = 0 then indA x else QRat.zero := by
        intro d hd
        have hdlt := List.mem_range.mp hd
        by_cases hd0 : d = 0
        · subst hd0
          simp only [ite_true, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hxlt]
          dsimp only [indA]; by_cases hxa : x ∈ A <;> simp [hxa] <;> decide
        · simp only [hd0, ite_false, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt hxlt]
          -- Show at least one of the 4 points is NOT in `A`!
          have hnotall : ¬ (x ∈ A ∧ (x + d) % P ∈ A ∧ (x + 2 * d) % P ∈ A ∧ (x + 3 * d) % P ∈ A) := by
            rintro ⟨h0, h1, h2, h3⟩
            have hxN := hA.2.1 x h0
            by_cases hdN : d < N
            · have e1 : (x + d) % P = x + d := Nat.mod_eq_of_lt (by omega)
              have e2 : (x + 2 * d) % P = x + 2 * d := Nat.mod_eq_of_lt (by omega)
              have e3 : (x + 3 * d) % P = x + 3 * d := Nat.mod_eq_of_lt (by omega)
              rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
              exact hA.2.2 x d (by omega) h0 h1 h2 h3
            · by_cases hdhi : P - N < d
              · let d' := P - d
                let y := (x + 3 * d) % P
                have hyN : y < N := hA.2.1 y h3
                have hd'1 : 1 ≤ d' := by omega
                have hd'N : d' < N := by omega
                have hy1 : y + d' = (x + 2 * d) % P := by
                  have hmod : (y + d') % P = (x + 2 * d) % P := by
                    dsimp only [y, d']
                    have hadd : x + 3 * d + (P - d) = x + 2 * d + P := by omega
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mod_right]
                  rw [← Nat.mod_eq_of_lt (by omega : y + d' < P)]; exact hmod
                have hy2 : y + 2 * d' = (x + d) % P := by
                  have hmod : (y + 2 * d') % P = (x + d) % P := by
                    dsimp only [y, d']
                    have hadd : x + 3 * d + 2 * (P - d) = x + d + 2 * P := by omega
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mul_mod_self_right]
                  rw [← Nat.mod_eq_of_lt (by omega : y + 2 * d' < P)]; exact hmod
                have hy3 : y + 3 * d' = x := by
                  have hmod : (y + 3 * d') % P = x % P := by
                    dsimp only [y, d']
                    have hadd : x + 3 * d + 3 * (P - d) = x + 3 * P := by omega
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mul_mod_self_right]
                  rw [← Nat.mod_eq_of_lt (by omega : y + 3 * d' < P), hmod, Nat.mod_eq_of_lt (by omega : x < P)]
                rw [← hy1] at h2; rw [← hy2] at h1; rw [← hy3] at h0
                exact hA.2.2 y d' hd'1 h3 h2 h1 h0
              · -- `N ≤ d ≤ P - N`, so `N ≤ x + d < P`, contradicting `(x + d) % P ∈ A`!
                have hxd : (x + d) % P = x + d := Nat.mod_eq_of_lt (by omega)
                rw [hxd] at h1; have := hA.2.1 (x + d) h1; omega
          by_cases h0 : x ∈ A
          · by_cases h1 : (x + d) % P ∈ A
            · by_cases h2 : (x + 2 * d) % P ∈ A
              · have h3 : (x + 3 * d) % P ∉ A := fun hm => hnotall ⟨h0, h1, h2, hm⟩
                dsimp only [indA]; simp only [h0, h1, h2, h3, ite_true, ite_false]; decide
              · dsimp only [indA]; simp only [h0, h1, h2, ite_true, ite_false]
                by_cases h3 : (x + 3 * d) % P ∈ A <;> simp [h3] <;> decide
            · dsimp only [indA]; simp only [h0, h1, ite_true, ite_false]
              by_cases h2 : (x + 2 * d) % P ∈ A <;> by_cases h3 : (x + 3 * d) % P ∈ A <;> simp [h2, h3] <;> decide
          · dsimp only [indA]; simp only [h0, ite_false]
            by_cases h1 : (x + d) % P ∈ A <;> by_cases h2 : (x + 2 * d) % P ∈ A <;> by_cases h3 : (x + 3 * d) % P ∈ A <;> simp [h1, h2, h3] <;> decide
      have hsum := rSum_le_rSum (List.range P) honly0
      have hdelta : rSum (List.range P) (fun d => if d = 0 then indA x else QRat.zero) ≈q indA x := by
        cases hPeq : P with
        | zero => omega
        | succ P' =>
          have hrange_succ0 : ∀ k : Nat, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
            intro k; induction k with
            | zero => rfl
            | succ m ih =>
              calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
                _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
                _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
                _ = 0 :: (List.range (m + 1)).map (· + 1) := by
                  rw [List.range_succ, List.map_append]; simp
          rw [hrange_succ0 P']; simp only [rSum, ite_true]
          have htail : rSum ((List.range P').map (· + 1)) (fun d => if d = 0 then indA x else QRat.zero) ≈q QRat.zero := by
            have h0 : ∀ z ∈ (List.range P').map (· + 1), (if z = 0 then indA x else QRat.zero) ≈q QRat.zero := by
              intro z hz; rw [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; simp; exact QRat.eqv_refl _
            have h1 := rSum_eqv_congr _ h0
            have h2 := rSum_const ((List.range P').map (· + 1)) QRat.zero
            have h3 : QRat.ofNat ((List.range P').map (· + 1)).length * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.ofNat QRat.zero; change (((((List.range P').map (· + 1)).length) : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
            exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) htail) (QRat.add_zero_eqv _)
      exact QRat.le_of_eqv_right hsum hdelta
    have hsum := rSum_le_rSum (List.range P) hterm
    have hA_sum : rSum (List.range P) indA ≈q QRat.ofNat A.length := by
      -- Same counting argument as above.
      have hgen : ∀ l : List Nat, rSum l indA ≈q QRat.ofNat (l.filter (fun x => decide (x ∈ A))).length := by
        intro l; induction l with
        | nil => simp [rSum, QRat.ofNat]; decide
        | cons x xs ih =>
          simp only [rSum, List.filter_cons, indA]
          by_cases hm : x ∈ A
          · simp only [hm, decide_true, ite_true, List.length_cons]
            have hadd := QRat.eqv_add_congr (QRat.eqv_refl QRat.one) ih
            have hstep : QRat.one + QRat.ofNat (xs.filter (fun y => decide (y ∈ A))).length ≈q
                QRat.ofNat ((xs.filter (fun y => decide (y ∈ A))).length + 1) := by
              unfold QRat.eqv QRat.one QRat.ofNat
              change (1 * 1 + ((xs.filter (fun y => decide (y ∈ A))).length : Int) * 1) * 1 =
                ((((xs.filter (fun y => decide (y ∈ A))).length + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
              simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
            exact QRat.eqv_trans hadd hstep
          · simp only [hm, decide_false, ite_false]
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
      have hlen : ((List.range P).filter (fun x => decide (x ∈ A))).length = A.length := by
        have hle1 := length_le_of_inj_into (l₁ := (List.range P).filter (fun x => decide (x ∈ A))) (l₂ := A)
          id (List.Pairwise.filter _ List.nodup_range)
          (fun x hx => by simpa using (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
        have hle2 := length_le_of_inj_into (l₁ := A) (l₂ := (List.range P).filter (fun x => decide (x ∈ A)))
          id hA.1 (fun x hx => by
            rw [List.mem_filter, List.mem_range]
            have hlt := hA.2.1 x hx; exact ⟨Nat.lt_trans hlt (by omega : N < P), by simpa using hx⟩) (fun _ _ _ _ h => h)
        omega
      rw [← hlen]; exact hgen (List.range P)
    exact QRat.le_of_eqv_right hsum hA_sum
  -- 2. Lower bound on `slopeForm P 0 1 2 3 αI αI αI αI`: `≥ N² / (32 D⁴)`.
  have hcountI : QRat.ofNat (N * N) ≤ QRat.ofNat (32 * D ^ 4) * slopeForm P 0 1 2 3 αI αI αI αI := by
    let α4 := (α * α) * (α * α)
    have hα4_nn : QRat.zero ≤ α4 := QRat.sq_nonneg (α * α)
    have hterm_ge : ∀ x ∈ List.range P, ∀ d ∈ List.range P,
        (if x < N / 4 ∧ d < N / 4 then α4 else QRat.zero) ≤
        αI ((x + 0 * d) % P) * αI ((x + 1 * d) % P) * αI ((x + 2 * d) % P) * αI ((x + 3 * d) % P) := by
      intro x _ d _
      by_cases hxd : x < N / 4 ∧ d < N / 4
      · simp only [hxd]
        have e0 : (x + 0 * d) % P = x := by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
        have e1 : (x + 1 * d) % P = x + d := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (x + 2 * d) % P = x + 2 * d := Nat.mod_eq_of_lt (by omega)
        have e3 : (x + 3 * d) % P = x + 3 * d := Nat.mod_eq_of_lt (by omega)
        rw [e0, e1, e2, e3]; dsimp only [αI, indI]
        have l0 : x < N := by omega
        have l1 : x + d < N := by omega
        have l2 : x + 2 * d < N := by omega
        have l3 : x + 3 * d < N := by omega
        simp only [l0, l1, l2, l3, ite_true]
        have heq : α4 ≈q ((α * QRat.one) * (α * QRat.one)) * (α * QRat.one) * (α * QRat.one) := by
          have m1 := QRat.eqv_symm (QRat.mul_one_eqv α)
          have h := QRat.eqv_mul_congr (QRat.eqv_mul_congr m1 m1) (QRat.eqv_mul_congr m1 m1)
          exact QRat.eqv_trans h (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        exact QRat.le_of_eqv_right (QRat.le_refl _) heq
      · simp only [hxd, ite_false]
        have hnn : ∀ u : Nat, QRat.zero ≤ αI u := fun u => by
          dsimp only [αI, indI]; by_cases hu : u < N <;> simp only [hu, ite_true, ite_false]
          · exact QRat.le_of_eqv_right hα_nn (QRat.eqv_symm (QRat.mul_one_eqv α))
          · exact QRat.le_of_eqv_right (QRat.le_refl QRat.zero) (by
              unfold QRat.eqv QRat.zero; change 0 * ((α.den * 1 : Nat) : Int) = (α.num * 0) * 1; grind)
        have hmul_nn : ∀ u v : QRat, QRat.zero ≤ u → QRat.zero ≤ v → QRat.zero ≤ u * v := by
          intro u v hu hv
          change (0 : Int) * (u.den : Int) ≤ u.num * 1 at hu
          change (0 : Int) * (v.den : Int) ≤ v.num * 1 at hv
          change (0 : Int) * ((u.den * v.den : Nat) : Int) ≤ (u.num * v.num) * 1
          have := Int.mul_nonneg (by omega : 0 ≤ u.num) (by omega : 0 ≤ v.num); omega
        exact hmul_nn _ _ (hmul_nn _ _ (hmul_nn _ _ (hnn _) (hnn _)) (hnn _)) (hnn _)
    have hsum_ge := rSum_le_rSum (List.range P) fun x hx => rSum_le_rSum (List.range P) fun d hd => hterm_ge x hx d hd
    -- Compute `∑_{x, d < P} (if x < N/4 ∧ d < N/4 then α4 else 0) = (N/4)² * α4`:
    have hcnt_box : rSum (List.range P) (fun x => rSum (List.range P) (fun d => if x < N / 4 ∧ d < N / 4 then α4 else QRat.zero)) ≈q
        QRat.ofNat ((N / 4) * (N / 4)) * α4 := by
      have hcnt1 : ∀ (m : Nat) (c : QRat), m ≤ P →
          rSum (List.range P) (fun u => if u < m then c else QRat.zero) ≈q QRat.ofNat m * c := by
        intro m c hm
        have hgen : ∀ k : Nat, rSum (List.range k) (fun u => if u < m then c else QRat.zero) ≈q QRat.ofNat (min k m) * c := by
          intro k; induction k with
          | zero =>
            simp only [List.range_zero, rSum, Nat.zero_min, QRat.ofNat]
            unfold QRat.eqv QRat.zero; change 0 * ((1 * c.den : Nat) : Int) = (0 * c.num) * 1; grind
          | succ j ih =>
            rw [List.range_succ]
            have ha := rSum_append (List.range j) [j] (fun u => if u < m then c else QRat.zero)
            have ht : rSum [j] (fun u => if u < m then c else QRat.zero) ≈q (if j < m then c else QRat.zero) :=
              QRat.add_zero_eqv _
            have hcomb := QRat.eqv_trans ha (QRat.eqv_add_congr ih ht)
            by_cases hjm : j < m
            · simp only [hjm, ite_true] at hcomb ⊢
              have hm1 : min j m = j := by omega
              have hm2 : min (j + 1) m = j + 1 := by omega
              rw [hm1] at hcomb; rw [hm2]
              have hstep : QRat.ofNat j * c + c ≈q QRat.ofNat (j + 1) * c := by
                unfold QRat.eqv QRat.ofNat
                change (((j : Int) * c.num) * (c.den : Int) + c.num * ((1 * c.den : Nat) : Int)) * ((1 * c.den : Nat) : Int) =
                  (((j + 1 : Nat) : Int) * c.num) * (((1 * c.den) * c.den : Nat) : Int)
                simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
              exact QRat.eqv_trans hcomb hstep
            · simp only [hjm, ite_false] at hcomb ⊢
              have hm1 : min j m = m := by omega
              have hm2 : min (j + 1) m = m := by omega
              rw [hm1] at hcomb; rw [hm2]
              exact QRat.eqv_trans hcomb (QRat.add_zero_eqv _)
        have h := hgen P
        have hmin : min P m = m := by omega
        rwa [hmin] at h
      have hinner : ∀ x ∈ List.range P,
          rSum (List.range P) (fun d => if x < N / 4 ∧ d < N / 4 then α4 else QRat.zero) ≈q
          (if x < N / 4 then QRat.ofNat (N / 4) * α4 else QRat.zero) := by
        intro x _
        by_cases hx4 : x < N / 4
        · simp only [hx4, true_and, ite_true]; exact hcnt1 (N / 4) α4 (by omega)
        · simp only [hx4, false_and, ite_false]
          have h0 := rSum_const (List.range P) QRat.zero
          have hz : QRat.ofNat (List.range P).length * QRat.zero ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range P).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
          exact QRat.eqv_trans h0 hz
      have s1 := rSum_eqv_congr (List.range P) hinner
      have s2 := hcnt1 (N / 4) (QRat.ofNat (N / 4) * α4) (by omega)
      have s3 : QRat.ofNat (N / 4) * (QRat.ofNat (N / 4) * α4) ≈q QRat.ofNat ((N / 4) * (N / 4)) * α4 := by
        unfold QRat.eqv QRat.ofNat
        change (((N / 4 : Nat) : Int) * (((N / 4 : Nat) : Int) * α4.num)) * ((1 * α4.den : Nat) : Int) =
          ((((N / 4) * (N / 4) : Nat) : Int) * α4.num) * ((1 * (1 * α4.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    have hD4_α4 : QRat.one ≤ QRat.ofNat (D ^ 4) * α4 := by
      have h2 := qrat_sq_le_sq (by decide : QRat.zero ≤ QRat.one) hα_lb
      have h4 := qrat_sq_le_sq (by decide : QRat.zero ≤ QRat.one * QRat.one) h2
      have hrew : ((QRat.ofNat D * α) * (QRat.ofNat D * α)) * ((QRat.ofNat D * α) * (QRat.ofNat D * α)) ≈q
          QRat.ofNat (D ^ 4) * α4 := by
        have hp4 : D ^ 4 = (D * D) * (D * D) := by simp [Nat.pow_succ]; grind
        rw [hp4]; unfold α4 QRat.eqv QRat.ofNat
        change ((((D : Int) * α.num) * ((D : Int) * α.num)) * (((D : Int) * α.num) * ((D : Int) * α.num))) *
            ((1 * ((α.den * α.den) * (α.den * α.den)) : Nat) : Int) =
          ((((D * D) * (D * D) : Nat) : Int) * ((α.num * α.num) * (α.num * α.num))) *
            ((((1 * α.den) * (1 * α.den)) * ((1 * α.den) * (1 * α.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left (by decide : QRat.one * QRat.one * (QRat.one * QRat.one) ≈q QRat.one)
        (QRat.le_of_eqv_right h4 hrew)
    have h32N : N * N ≤ 32 * ((N / 4) * (N / 4)) := by
      have h1 : 4 * (N / 4) + 3 ≥ N := by omega
      have h2 : 3 * N ≤ 4 * (4 * (N / 4)) := by omega
      have h3 : (3 * N) * (3 * N) ≤ (16 * (N / 4)) * (16 * (N / 4)) := Nat.mul_le_mul (by omega) (by omega)
      -- `9 * N^2 ≤ 256 * (N/4)^2`, so `9 * N^2 ≤ 9 * 32 * (N/4)^2 = 288 * (N/4)^2`!
      have h4 : 9 * (N * N) ≤ 288 * ((N / 4) * (N / 4)) := by grind
      omega
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (32 * D ^ 4))
      (QRat.le_of_eqv_left (QRat.eqv_symm hcnt_box) hsum_ge)
    have hlb : QRat.ofNat (N * N) ≤ QRat.ofNat (32 * D ^ 4) * (QRat.ofNat ((N / 4) * (N / 4)) * α4) := by
      have hre : QRat.ofNat (32 * D ^ 4) * (QRat.ofNat ((N / 4) * (N / 4)) * α4) ≈q
          QRat.ofNat (32 * ((N / 4) * (N / 4))) * (QRat.ofNat (D ^ 4) * α4) := by
        unfold QRat.eqv QRat.ofNat
        change (((32 * D ^ 4 : Nat) : Int) * ((((N / 4) * (N / 4) : Nat) : Int) * α4.num)) * ((1 * (1 * α4.den) : Nat) : Int) =
          (((32 * ((N / 4) * (N / 4)) : Nat) : Int) * (((D ^ 4 : Nat) : Int) * α4.num)) * ((1 * (1 * α4.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hstep1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (32 * ((N / 4) * (N / 4)))) hD4_α4
      have hstep2 : QRat.ofNat (N * N) ≤ QRat.ofNat (32 * ((N / 4) * (N / 4))) * QRat.one := by
        unfold QRat.ofNat QRat.one
        change ((N * N : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤ (((32 * ((N / 4) * (N / 4)) : Nat) : Int) * 1) * 1
        simp only [Int.natCast_mul, Int.natCast_one]
        have := Int.ofNat_le.mpr h32N; simp only [Int.natCast_mul] at this; omega
      exact QRat.le_of_eqv_right (QRat.le_trans hstep2 hstep1) (QRat.eqv_symm hre)
    exact QRat.le_trans hlb hmul
  -- 3. Exact 4-term telescoping: `slopeForm αI⁴ - slopeForm indA⁴ = -(T₀ + T₁ + T₂ + T₃)`.
  let T₀ := slopeForm P 0 1 2 3 f indA indA indA
  let T₁ := slopeForm P 0 1 2 3 αI f indA indA
  let T₂ := slopeForm P 0 1 2 3 αI αI f indA
  let T₃ := slopeForm P 0 1 2 3 αI αI αI f
  have htel : slopeForm P 0 1 2 3 indA indA indA indA - slopeForm P 0 1 2 3 αI αI αI αI ≈q
      T₀ + T₁ + T₂ + T₃ := by
    have hpt : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : QRat,
        a0 * a1 * a2 * a3 - b0 * b1 * b2 * b3 ≈q
        (a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3 +
        b0 * b1 * (a2 - b2) * a3 + b0 * b1 * b2 * (a3 - b3) := by
      intro a0 a1 a2 a3 b0 b1 b2 b3
      -- Exact 3-step algebraic telescope using `x*y - z*w`!
      have hd0 : a0 * a1 * a2 * a3 - b0 * a1 * a2 * a3 ≈q (a0 - b0) * a1 * a2 * a3 := by
        have h := QRat.sub_mul_eqv a0 b0 a1
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_mul_congr h (QRat.eqv_refl a2)) (QRat.eqv_refl a3))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.sub_mul_eqv (a0 * a1) (b0 * a1) a2) (QRat.eqv_refl a3))
            (QRat.sub_mul_eqv (a0 * a1 * a2) (b0 * a1 * a2) a3)))
      have hd1 : b0 * a1 * a2 * a3 - b0 * b1 * a2 * a3 ≈q b0 * (a1 - b1) * a2 * a3 := by
        have h := QRat.mul_sub_eqv b0 a1 b1
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_mul_congr h (QRat.eqv_refl a2)) (QRat.eqv_refl a3))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.sub_mul_eqv (b0 * a1) (b0 * b1) a2) (QRat.eqv_refl a3))
            (QRat.sub_mul_eqv (b0 * a1 * a2) (b0 * b1 * a2) a3)))
      have hd2 : b0 * b1 * a2 * a3 - b0 * b1 * b2 * a3 ≈q b0 * b1 * (a2 - b2) * a3 := by
        have h := QRat.mul_sub_eqv (b0 * b1) a2 b2
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr h (QRat.eqv_refl a3))
          (QRat.sub_mul_eqv (b0 * b1 * a2) (b0 * b1 * b2) a3))
      have hd3 : b0 * b1 * b2 * a3 - b0 * b1 * b2 * b3 ≈q b0 * b1 * b2 * (a3 - b3) :=
        QRat.eqv_symm (QRat.mul_sub_eqv (b0 * b1 * b2) a3 b3)
      have hchain : ∀ u0 u1 u2 u3 u4 : QRat, u0 - u4 ≈q ((u0 - u1) + (u1 - u2)) + (u2 - u3) + (u3 - u4) := by
        intro u0 u1 u2 u3 u4
        have hstep : ∀ x y z : QRat, x - z ≈q (x - y) + (y - z) := by
          intro x y z; unfold QRat.eqv
          change (x.num * (z.den : Int) - z.num * (x.den : Int)) * (((x.den * y.den) * (y.den * z.den) : Nat) : Int) =
            ((x.num * (y.den : Int) - y.num * (x.den : Int)) * ((y.den * z.den : Nat) : Int) +
             (y.num * (z.den : Int) - z.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)) * ((x.den * z.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_trans (hstep u0 u3 u4) (QRat.eqv_add_congr
          (QRat.eqv_trans (hstep u0 u2 u3) (QRat.eqv_add_congr (hstep u0 u1 u2) (QRat.eqv_refl _)))
          (QRat.eqv_refl _))
      exact QRat.eqv_trans (hchain _ _ _ _ _)
        (QRat.eqv_add_congr (QRat.eqv_add_congr (QRat.eqv_add_congr hd0 hd1) hd2) hd3)
    have hs1 := QRat.eqv_symm (rSum_sub (List.range P)
      (fun x => rSum (List.range P) (fun d => indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) * indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P)))
      (fun x => rSum (List.range P) (fun d => αI ((x + 0 * d) % P) * αI ((x + 1 * d) % P) * αI ((x + 2 * d) % P) * αI ((x + 3 * d) % P))))
    have hs2 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_sub (List.range P)
      (fun d => indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) * indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P))
      (fun d => αI ((x + 0 * d) % P) * αI ((x + 1 * d) % P) * αI ((x + 2 * d) % P) * αI ((x + 3 * d) % P)))
    have hs3 := rSum_eqv_congr (List.range P) fun x _ => rSum_eqv_congr (List.range P) fun d _ =>
      hpt (indA ((x + 0 * d) % P)) (indA ((x + 1 * d) % P)) (indA ((x + 2 * d) % P)) (indA ((x + 3 * d) % P))
          (αI ((x + 0 * d) % P)) (αI ((x + 1 * d) % P)) (αI ((x + 2 * d) % P)) (αI ((x + 3 * d) % P))
    have hsplit : ∀ (a b c e : Nat → Nat → QRat),
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => a x d + b x d + c x d + e x d)) ≈q
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => a x d)) +
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => b x d)) +
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => c x d)) +
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => e x d)) := by
      intro a b c e
      have h1 := rSum_eqv_congr (List.range P) fun x _ =>
        QRat.eqv_trans (rSum_add (List.range P) (fun d => a x d + b x d + c x d) (fun d => e x d))
          (QRat.eqv_add_congr (QRat.eqv_trans (rSum_add (List.range P) (fun d => a x d + b x d) (fun d => c x d))
            (QRat.eqv_add_congr (rSum_add (List.range P) (fun d => a x d) (fun d => b x d)) (QRat.eqv_refl _)))
            (QRat.eqv_refl _))
      have h2 := rSum_add (List.range P)
        (fun x => rSum (List.range P) (fun d => a x d) + rSum (List.range P) (fun d => b x d) + rSum (List.range P) (fun d => c x d))
        (fun x => rSum (List.range P) (fun d => e x d))
      have h3 := rSum_add (List.range P)
        (fun x => rSum (List.range P) (fun d => a x d) + rSum (List.range P) (fun d => b x d))
        (fun x => rSum (List.range P) (fun d => c x d))
      have h4 := rSum_add (List.range P)
        (fun x => rSum (List.range P) (fun d => a x d))
        (fun x => rSum (List.range P) (fun d => b x d))
      exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_add_congr (QRat.eqv_trans h3 (QRat.eqv_add_congr h4 (QRat.eqv_refl _))) (QRat.eqv_refl _)))
    exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2 (QRat.eqv_trans hs3 (hsplit _ _ _ _)))
  -- 4. Since `slopeForm αI⁴ ≥ N² / (32 D⁴)` and `slopeForm indA⁴ ≤ A.length ≤ N ≤ N² / (64 D⁴)`,
  --    `|T₀ + T₁ + T₂ + T₃| ≥ N² / (64 D⁴) ≥ P² / (4096 D⁴)`, so one `|T_i| ≥ P² / (16384 D⁴)`!
  have hsum_lb : QRat.ofNat (P * P) ≤ QRat.ofNat (4096 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃) := by
    have hdiff_ge : QRat.ofNat (N * N) ≤ QRat.ofNat (64 * D ^ 4) * (slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA) := by
      have h1 := hcountI
      have h2 : QRat.ofNat (64 * D ^ 4) * slopeForm P 0 1 2 3 indA indA indA indA ≤ QRat.ofNat (N * N) := by
        have hm := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (64 * D ^ 4)) hcountA
        have h64 : 64 * D ^ 4 * A.length ≤ N * N := by
          have hstep : 64 * D ^ 4 * A.length ≤ 64 * D ^ 4 * N := Nat.mul_le_mul_left _ hAleN
          have hstep2 : 64 * D ^ 4 * N ≤ N * N := Nat.mul_le_mul_right N hN_large
          exact Nat.le_trans hstep hstep2
        exact QRat.le_trans hm (by
          unfold QRat.ofNat; change (((64 * D ^ 4 : Nat) : Int) * (A.length : Int)) * 1 ≤ ((N * N : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]
          have := Int.ofNat_le.mpr h64; simp only [Int.natCast_mul] at this; omega)
      -- `2 * (32 D⁴ * S_I) - 64 D⁴ * S_A ≥ 2 N² - N² = N²`!
      let SI := slopeForm P 0 1 2 3 αI αI αI αI
      let SA := slopeForm P 0 1 2 3 indA indA indA indA
      change ((N * N : Nat) : Int) * ((1 * SI.den : Nat) : Int) ≤ (((32 * D ^ 4 : Nat) : Int) * SI.num) * 1 at h1
      change (((64 * D ^ 4 : Nat) : Int) * SA.num) * 1 ≤ ((N * N : Nat) : Int) * ((1 * SA.den : Nat) : Int) at h2
      change ((N * N : Nat) : Int) * ((1 * (SI.den * SA.den) : Nat) : Int) ≤
        (((64 * D ^ 4 : Nat) : Int) * (SI.num * (SA.den : Int) - SA.num * (SI.den : Int))) * 1
      simp only [Int.natCast_mul, Int.natCast_one] at h1 h2 ⊢
      have hSId := QRat.den_int_pos SI; have hSAd := QRat.den_int_pos SA
      have ha := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hSAd)
      have hb := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hSId)
      grind
    have hP2_le : P * P ≤ 64 * (N * N) := by
      have h1 := Nat.mul_le_mul hP_le hP_le; grind
    have hneg_eq : slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA ≈q
        -(T₀ + T₁ + T₂ + T₃) := by
      have h1 : slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA ≈q
          -(slopeForm P 0 1 2 3 indA indA indA indA - slopeForm P 0 1 2 3 αI αI αI αI) := by
        let u := slopeForm P 0 1 2 3 αI αI αI αI; let v := slopeForm P 0 1 2 3 indA indA indA indA
        unfold QRat.eqv
        change (u.num * (v.den : Int) - v.num * (u.den : Int)) * ((v.den * u.den : Nat) : Int) =
          (-(v.num * (u.den : Int) - u.num * (v.den : Int))) * ((u.den * v.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans h1 (QRat.eqv_neg_congr htel)
    have htri : -(T₀ + T₁ + T₂ + T₃) ≤ qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃ :=
      QRat.le_trans (neg_le_qAbs _)
        (QRat.le_trans (qAbs_add_le _ _)
          (QRat.add_le_add (QRat.le_trans (qAbs_add_le _ _)
            (QRat.add_le_add (qAbs_add_le _ _) (QRat.le_refl _))) (QRat.le_refl _)))
    have hP_step := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 64) hdiff_ge
    have hP_lb : QRat.ofNat (P * P) ≤ QRat.ofNat 64 * QRat.ofNat (N * N) := by
      unfold QRat.ofNat; change ((P * P : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤ (64 * ((N * N : Nat) : Int)) * 1
      simp only [Int.natCast_mul, Int.natCast_one]
      have := Int.ofNat_le.mpr hP2_le; simp only [Int.natCast_mul] at this; omega
    have hcomb := QRat.le_trans hP_lb hP_step
    have hre : QRat.ofNat 64 * (QRat.ofNat (64 * D ^ 4) * (slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA)) ≈q
        QRat.ofNat (4096 * D ^ 4) * (-(T₀ + T₁ + T₂ + T₃)) := by
      have m1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat 64))
        (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (64 * D ^ 4))) hneg_eq)
      have m2 : QRat.ofNat 64 * (QRat.ofNat (64 * D ^ 4) * (-(T₀ + T₁ + T₂ + T₃))) ≈q
          QRat.ofNat (4096 * D ^ 4) * (-(T₀ + T₁ + T₂ + T₃)) := by
        unfold QRat.eqv QRat.ofNat; let X := -(T₀ + T₁ + T₂ + T₃)
        change (64 * (((64 * D ^ 4 : Nat) : Int) * X.num)) * ((1 * X.den : Nat) : Int) =
          (((4096 * D ^ 4 : Nat) : Int) * X.num) * ((1 * (1 * X.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans m1 m2
    exact QRat.le_trans (QRat.le_of_eqv_right hcomb hre)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4096 * D ^ 4)) htri)
  -- Pick the largest among `qAbs T₀, qAbs T₁, qAbs T₂, qAbs T₃`:
  have hex_big : QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₀ ∨
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₁ ∨
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₂ ∨
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₃ := by
    apply Classical.byContradiction; intro hnot
    have hlt0 := qrat_lt_of_not_le (fun h => hnot (Or.inl h))
    have hlt1 := qrat_lt_of_not_le (fun h => hnot (Or.inr (Or.inl h)))
    have hlt2 := qrat_lt_of_not_le (fun h => hnot (Or.inr (Or.inr (Or.inl h))))
    have hlt3 := qrat_lt_of_not_le (fun h => hnot (Or.inr (Or.inr (Or.inr h))))
    have hadd4 : ∀ a b c d U : QRat, a < U → b < U → c < U → d < U → a + b + c + d < QRat.ofNat 4 * U := by
      intro a b c d U ha hb hc hd
      have hle_lt : ∀ x y z w : QRat, x < y → z < w → x + z < y + w := by
        intro x y z w h1 h2
        change x.num * (y.den : Int) < y.num * (x.den : Int) at h1
        change z.num * (w.den : Int) < w.num * (z.den : Int) at h2
        change (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den * w.den : Nat) : Int) <
          (y.num * (w.den : Int) + w.num * (y.den : Int)) * ((x.den * z.den : Nat) : Int)
        simp only [Int.natCast_mul]
        have hxd := QRat.den_int_pos x; have hyd := QRat.den_int_pos y
        have hzd := QRat.den_int_pos z; have hwd := QRat.den_int_pos w
        have m1 := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hzd hwd)
        have m2 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos hxd hyd)
        grind
      have hs := hle_lt _ _ _ _ (hle_lt _ _ _ _ (hle_lt _ _ _ _ ha hb) hc) hd
      have h4U : U + U + U + U ≈q QRat.ofNat 4 * U := by
        unfold QRat.eqv QRat.ofNat
        change ((((U.num * (U.den : Int) + U.num * (U.den : Int)) * (U.den : Int) + U.num * ((U.den * U.den : Nat) : Int)) * (U.den : Int) +
            U.num * (((U.den * U.den) * U.den : Nat) : Int))) * ((1 * U.den : Nat) : Int) =
          (4 * U.num) * ((((U.den * U.den) * U.den) * U.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      change (a + b + c + d).num * ((U + U + U + U).den : Int) < (U + U + U + U).num * ((a + b + c + d).den : Int) at hs
      unfold QRat.eqv at h4U
      have h1d := QRat.den_int_pos (U + U + U + U); have h2d := QRat.den_int_pos (QRat.ofNat 4 * U)
      have h3d := QRat.den_int_pos (a + b + c + d)
      change (a + b + c + d).num * ((QRat.ofNat 4 * U).den : Int) < (QRat.ofNat 4 * U).num * ((a + b + c + d).den : Int)
      have m1 := Int.mul_lt_mul_of_pos_right hs h2d
      have m2 : (U + U + U + U).num * ((a + b + c + d).den : Int) * ((QRat.ofNat 4 * U).den : Int) =
          (QRat.ofNat 4 * U).num * ((a + b + c + d).den : Int) * ((U + U + U + U).den : Int) := by grind
      have m3 : (a + b + c + d).num * ((QRat.ofNat 4 * U).den : Int) * ((U + U + U + U).den : Int) <
          (QRat.ofNat 4 * U).num * ((a + b + c + d).den : Int) * ((U + U + U + U).den : Int) := by grind
      exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt h1d)
    have h4 := hadd4 _ _ _ _ (QRat.ofNat (P * P)) hlt0 hlt1 hlt2 hlt3
    -- `16384 * D⁴ * (|T₀|+|T₁|+|T₂|+|T₃|) < 4 * P²`, contradicting `4 * P² ≤ 16384 * D⁴ * (|T₀|+|T₁|+|T₂|+|T₃|)`!
    have hdist : QRat.ofNat (16384 * D ^ 4) * qAbs T₀ + QRat.ofNat (16384 * D ^ 4) * qAbs T₁ +
        QRat.ofNat (16384 * D ^ 4) * qAbs T₂ + QRat.ofNat (16384 * D ^ 4) * qAbs T₃ ≈q
        QRat.ofNat 4 * (QRat.ofNat (4096 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃)) := by
      have s1 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (16384 * D ^ 4)) (qAbs T₀ + qAbs T₁ + qAbs T₂) (qAbs T₃))
      have s2 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (16384 * D ^ 4)) (qAbs T₀ + qAbs T₁) (qAbs T₂))
      have s3 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (16384 * D ^ 4)) (qAbs T₀) (qAbs T₁))
      have s4 := QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_trans (QRat.eqv_add_congr s3 (QRat.eqv_refl _)) s2) (QRat.eqv_refl _)) s1
      have s5 : QRat.ofNat (16384 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃) ≈q
          QRat.ofNat 4 * (QRat.ofNat (4096 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃)) := by
        unfold QRat.eqv QRat.ofNat; let X := qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃
        change (((16384 * D ^ 4 : Nat) : Int) * X.num) * ((1 * (1 * X.den) : Nat) : Int) =
          (4 * (((4096 * D ^ 4 : Nat) : Int) * X.num)) * ((1 * X.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s4 s5
    have hge := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) hsum_lb
    have hge' := QRat.le_of_eqv_right hge (QRat.eqv_symm hdist)
    let L := QRat.ofNat (16384 * D ^ 4) * qAbs T₀ + QRat.ofNat (16384 * D ^ 4) * qAbs T₁ +
      QRat.ofNat (16384 * D ^ 4) * qAbs T₂ + QRat.ofNat (16384 * D ^ 4) * qAbs T₃
    let R := QRat.ofNat 4 * QRat.ofNat (P * P)
    change L.num * (R.den : Int) < R.num * (L.den : Int) at h4
    change R.num * (L.den : Int) ≤ L.num * (R.den : Int) at hge'
    omega
  -- 5. Apply `weighted_gvn_density_cap` to whichever `T_i` is large!
  have hindA_bd : ∀ x, x < P → qAbs (indA x) ≤ QRat.one := fun x _ => by
    dsimp only [indA]; by_cases h : x ∈ A <;> simp [h] <;> decide
  have hαI_bd : ∀ x, x < P → qAbs (αI x) ≤ QRat.one := fun x _ => by
    dsimp only [αI, indI]; by_cases h : x < N <;> simp only [h, ite_true, ite_false]
    · exact qAbs_mul_le_one (qAbs_le_iff.mpr ⟨QRat.le_trans (by decide) hα_nn, hα_le1⟩) (by decide)
    · exact qAbs_mul_le_one (qAbs_le_iff.mpr ⟨QRat.le_trans (by decide) hα_nn, hα_le1⟩) (by decide)
  let M := QRat.ofNat A.length
  have hmA : W0 P indA ≤ M := by
    have he : W0 P indA ≈q M := by
      apply QRat.eqv_trans (rSum_eqv_congr (List.range P) ?_) hA_sum
      intro x _
      unfold indA
      by_cases hx : x∈A <;> simp only [hx,ite_true,ite_false] <;> decide
    exact QRat.le_of_eqv_left he (QRat.le_refl _)
  have hmI : W0 P αI ≤ M := by
    have h : W0 P αI ≤ rSum (List.range P) αI := by
      apply rSum_le_rSum; intro x hxP
      have hn : QRat.zero ≤ αI x := by
        unfold αI indI
        by_cases hx : x<N
        · simp only [hx,ite_true]; exact QRat.le_of_eqv_right hα_nn (QRat.eqv_symm (QRat.mul_one_eqv _))
        · simp only [hx,ite_false]; exact QRat.le_of_eqv_right (QRat.le_refl _) (QRat.eqv_symm (mass_zero_mul_eqv _))
      have hb : αI x ≤ QRat.one := (qAbs_le_iff.mp (hαI_bd x (List.mem_range.mp hxP))).2
      exact QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hn hb) (QRat.mul_one_eqv _)
    exact QRat.le_of_eqv_right h hI_sum
  have hDA : D*A.length ≤ P := by
    have h := Nat.div_mul_le_self N A.length
    dsimp only [D]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have h8step : ∀ (T : QRat),
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T →
      ((T * T) * (T * T)) * ((T * T) * (T * T)) ≤
        ((((M*M)*(M*M))*((M*M)*(M*M)))*((M*M)*M))*(QRat.ofNat P*U3Raw P f) →
      QRat.ofNat (P * P * P * P) ≤ QRat.ofNat (2 ^ 112 * D ^ 21) * U3Raw P f := by
    intro T hlb hT8
    have h2 := qrat_sq_le_sq (qrat_ofNat_nonneg (P * P)) hlb
    have h4 := qrat_sq_le_sq (QRat.sq_nonneg _) h2
    have h8 := qrat_sq_le_sq (QRat.sq_nonneg _) h4
    -- Simplify LHS = `P^16` and RHS = `(2^112 * D^32) * T^8`:
    have hT8_eq : (((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T)) *
        ((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T))) *
        (((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T)) *
        ((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T))) ≈q
        QRat.ofNat (2 ^ 112 * D ^ 32) * (((T * T) * (T * T)) * ((T * T) * (T * T))) := by
      have hsq2 : (QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T) ≈q
          QRat.ofNat ((16384 * D ^ 4) ^ 2) * (T * T) := by
        have hq := qAbs_sq_eqv T
        have h1 : (QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T) ≈q
            QRat.ofNat ((16384 * D ^ 4) ^ 2) * (qAbs T * qAbs T) := by
          unfold QRat.eqv QRat.ofNat; let a := qAbs T; let K := 16384 * D ^ 4
          have hsq : K ^ 2 = K * K := by simp [Nat.pow_succ]
          rw [hsq]
          change (((K : Int) * a.num) * ((K : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
            (((K * K : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) hq)
      have hpow4 : (QRat.ofNat ((16384 * D ^ 4) ^ 2) * (T * T)) * (QRat.ofNat ((16384 * D ^ 4) ^ 2) * (T * T)) ≈q
          QRat.ofNat ((16384 * D ^ 4) ^ 4) * ((T * T) * (T * T)) := by
        unfold QRat.eqv QRat.ofNat; let a := T * T; let K := (16384 * D ^ 4) ^ 2
        have hp : (16384 * D ^ 4) ^ 4 = K * K := by dsimp only [K]; rw [← Nat.pow_add]
        rw [hp]
        change (((K : Int) * a.num) * ((K : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
          (((K * K : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hpow8 : (QRat.ofNat ((16384 * D ^ 4) ^ 4) * ((T * T) * (T * T))) *
          (QRat.ofNat ((16384 * D ^ 4) ^ 4) * ((T * T) * (T * T))) ≈q
          QRat.ofNat (2 ^ 112 * D ^ 32) * (((T * T) * (T * T)) * ((T * T) * (T * T))) := by
        unfold QRat.eqv QRat.ofNat; let a := (T * T) * (T * T); let K := (16384 * D ^ 4) ^ 4
        have hp : 2 ^ 112 * D ^ 32 = K * K := by
          dsimp only [K]; rw [← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]
        rw [hp]
        change (((K : Int) * a.num) * ((K : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
          (((K * K : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have s2 := QRat.eqv_trans (QRat.eqv_mul_congr hsq2 hsq2) hpow4
      exact QRat.eqv_trans (QRat.eqv_mul_congr s2 s2) hpow8
    have hP16 : QRat.ofNat (P ^ 16) ≈q (((QRat.ofNat (P * P) * QRat.ofNat (P * P)) *
        (QRat.ofNat (P * P) * QRat.ofNat (P * P))) *
        ((QRat.ofNat (P * P) * QRat.ofNat (P * P)) * (QRat.ofNat (P * P) * QRat.ofNat (P * P)))) := by
      have hp : P ^ 16 = (((P * P) * (P * P)) * ((P * P) * (P * P))) * (((P * P) * (P * P)) * ((P * P) * (P * P))) := by
        simp [Nat.pow_succ]; grind
      rw [hp]; unfold QRat.eqv QRat.ofNat
      change (((((P * P) * (P * P)) * ((P * P) * (P * P))) * (((P * P) * (P * P)) * ((P * P) * (P * P))) : Nat) : Int) *
          ((((((1 * 1) * (1 * 1)) * ((1 * 1) * (1 * 1))) * (((1 * 1) * (1 * 1)) * ((1 * 1) * (1 * 1)))) : Nat) : Int) =
        (((((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * (((P * P : Nat) : Int) * ((P * P : Nat) : Int))) *
         ((((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * (((P * P : Nat) : Int) * ((P * P : Nat) : Int)))) * 1
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcomb := QRat.le_trans (QRat.le_of_eqv_left hP16 (QRat.le_of_eqv_right h8 hT8_eq))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 ^ 112 * D ^ 32)) hT8)
    let U := U3Raw P f
    have hU := u3_nonneg P (by omega) f
    have hcoef : (2^112*D^32)*A.length^11 ≤ (2^112*D^21)*P^11 := by
      have hh := Nat.pow_le_pow_left hDA 11
      rw [Nat.mul_pow] at hh
      have he : D^32=D^21*D^11 := by rw [← Nat.pow_add]
      rw [he]
      have hm := Nat.mul_le_mul_left (2^112*D^21) hh
      simpa [Nat.mul_assoc] using hm
    have q2 : M*M ≈q QRat.ofNat (A.length^2) := by
      rw [show A.length^2=A.length*A.length by simp [Nat.pow_succ]]
      exact mass_nat_mul _ _
    have q4 : (M*M)*(M*M) ≈q QRat.ofNat (A.length^4) := by
      rw [show A.length^4=A.length^2*A.length^2 by rw [← Nat.pow_add]]
      exact QRat.eqv_trans (QRat.eqv_mul_congr q2 q2) (mass_nat_mul _ _)
    have q8 : ((M*M)*(M*M))*((M*M)*(M*M)) ≈q QRat.ofNat (A.length^8) := by
      rw [show A.length^8=A.length^4*A.length^4 by rw [← Nat.pow_add]]
      exact QRat.eqv_trans (QRat.eqv_mul_congr q4 q4) (mass_nat_mul _ _)
    have q3 : (M*M)*M ≈q QRat.ofNat (A.length^3) := by
      rw [show A.length^3=A.length^2*A.length by rw [Nat.pow_succ]]
      exact QRat.eqv_trans (QRat.eqv_mul_congr q2 (QRat.eqv_refl _)) (mass_nat_mul _ _)
    have hM11 : ((((M*M)*(M*M))*((M*M)*(M*M)))*((M*M)*M)) ≈q QRat.ofNat (A.length^11) := by
      rw [show A.length^11=A.length^8*A.length^3 by rw [← Nat.pow_add]]
      exact QRat.eqv_trans (QRat.eqv_mul_congr q8 q3) (mass_nat_mul _ _)
    have hr1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (2^112*D^32)))
      (QRat.eqv_mul_congr hM11 (QRat.eqv_refl (QRat.ofNat P*U)))
    have hrew : QRat.ofNat (2^112*D^32) * (QRat.ofNat (A.length^11) * (QRat.ofNat P*U)) ≈q
        QRat.ofNat ((2^112*D^32)*A.length^11) * (QRat.ofNat P*U) := by
      exact QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        (QRat.eqv_mul_congr (mass_nat_mul _ _) (QRat.eqv_refl _))
    have hcomb' := QRat.le_of_eqv_right hcomb (QRat.eqv_trans hr1 hrew)
    have hc : QRat.ofNat ((2^112*D^32)*A.length^11) ≤ QRat.ofNat ((2^112*D^21)*P^11) := by
      change (((2^112*D^32)*A.length^11 : Nat) : Int)*1 ≤ (((2^112*D^21)*P^11 : Nat) : Int)*1
      simpa only [Int.mul_one] using Int.ofNat_le.mpr hcoef
    have hc2 := QRat.mul_le_mul_of_nonneg_right hc (mass_nonneg_mul (qrat_ofNat_nonneg P) hU)
    have hcomb'' := QRat.le_trans hcomb' hc2
    have hP12_pos : (0:Int)<((P^12:Nat):Int) := by
      have : 0<P^12 := Nat.pow_pos (by omega)
      omega
    have hp16 : P^16=P^12*(P*P*P*P) := by
      have h4 : P*P*P*P=P^4 := by simp [Nat.pow_succ]
      rw [h4,← Nat.pow_add]
    have hp12 : P^12=P^11*P := by rw [Nat.pow_succ]
    change ((P^16:Nat):Int)*((1*(1*U.den):Nat):Int) ≤
      ((((2^112*D^21)*P^11 : Nat):Int)*((P:Int)*U.num))*1 at hcomb''
    rw [hp16,hp12] at hcomb''
    change ((P*P*P*P:Nat):Int)*((1*U.den:Nat):Int) ≤ (((2^112*D^21:Nat):Int)*U.num)*1
    simp only [Int.natCast_mul,Int.natCast_one] at hcomb'' ⊢
    have hh : (((P^11:Nat):Int)*(P:Int))*(((P:Int)*(P:Int)*(P:Int)*(P:Int))*(U.den:Int)) ≤
      (((P^11:Nat):Int)*(P:Int))*(((2^112*D^21:Nat):Int)*U.num) := by grind
    have res := Int.le_of_mul_le_mul_left hh (by rw [← Int.natCast_mul,← hp12]; exact hP12_pos)
    grind
  have hP4 : 4 < P := by omega
  rcases hex_big with h0 | h1 | h2 | h3
  · -- `T₀ = slopeForm 0 1 2 3 f indA indA indA = slopeForm 1 2 3 0 indA indA indA f`
    have hperm : T₀ ≈q slopeForm P 1 2 3 0 indA indA indA f := by
      apply rSum_eqv_congr (List.range P); intro x _
      apply rSum_eqv_congr (List.range P); intro d _
      let a := f ((x + 0 * d) % P); let b := indA ((x + 1 * d) % P)
      let c := indA ((x + 2 * d) % P); let e := indA ((x + 3 * d) % P)
      unfold QRat.eqv
      change (((a.num * b.num) * c.num) * e.num) * ((((b.den * c.den) * e.den) * a.den : Nat) : Int) =
        (((b.num * c.num) * e.num) * a.num) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hgvn := weighted_gvn_density_cap (s0 := 1) (s1 := 2) (s2 := 3) (s3 := 0) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      indA indA indA f M hindA_bd hindA_bd hindA_bd hf_bd hmA hmA hmA
    have hT8 := QRat.le_of_eqv_left (QRat.eqv_mul_congr
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))) hgvn
    exact h8step T₀ h0 hT8
  · -- `T₁ = slopeForm 0 1 2 3 αI f indA indA = slopeForm 0 2 3 1 αI indA indA f`
    have hperm : T₁ ≈q slopeForm P 0 2 3 1 αI indA indA f := by
      apply rSum_eqv_congr (List.range P); intro x _
      apply rSum_eqv_congr (List.range P); intro d _
      let a := αI ((x + 0 * d) % P); let b := f ((x + 1 * d) % P)
      let c := indA ((x + 2 * d) % P); let e := indA ((x + 3 * d) % P)
      unfold QRat.eqv
      change (((a.num * b.num) * c.num) * e.num) * ((((a.den * c.den) * e.den) * b.den : Nat) : Int) =
        (((a.num * c.num) * e.num) * b.num) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hgvn := weighted_gvn_density_cap (s0 := 0) (s1 := 2) (s2 := 3) (s3 := 1) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      αI indA indA f M hαI_bd hindA_bd hindA_bd hf_bd hmI hmA hmA
    have hT8 := QRat.le_of_eqv_left (QRat.eqv_mul_congr
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))) hgvn
    exact h8step T₁ h1 hT8
  · -- `T₂ = slopeForm 0 1 2 3 αI αI f indA = slopeForm 0 1 3 2 αI αI indA f`
    have hperm : T₂ ≈q slopeForm P 0 1 3 2 αI αI indA f := by
      apply rSum_eqv_congr (List.range P); intro x _
      apply rSum_eqv_congr (List.range P); intro d _
      let a := αI ((x + 0 * d) % P); let b := αI ((x + 1 * d) % P)
      let c := f ((x + 2 * d) % P); let e := indA ((x + 3 * d) % P)
      unfold QRat.eqv
      change (((a.num * b.num) * c.num) * e.num) * ((((a.den * b.den) * e.den) * c.den : Nat) : Int) =
        (((a.num * b.num) * e.num) * c.num) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hgvn := weighted_gvn_density_cap (s0 := 0) (s1 := 1) (s2 := 3) (s3 := 2) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      αI αI indA f M hαI_bd hαI_bd hindA_bd hf_bd hmI hmI hmA
    have hT8 := QRat.le_of_eqv_left (QRat.eqv_mul_congr
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))) hgvn
    exact h8step T₂ h2 hT8
  · -- `T₃ = slopeForm 0 1 2 3 αI αI αI f`: already in slot 3!
    have hgvn := weighted_gvn_density_cap (s0 := 0) (s1 := 1) (s2 := 2) (s3 := 3) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      αI αI αI f M hαI_bd hαI_bd hαI_bd hf_bd hmI hmI hmI
    exact h8step T₃ h3 hgvn


#print axioms four_ap_free_weighted_u3
end M03.Weighted
