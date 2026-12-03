import Lasserre3PrimalSliceA
import Lasserre3PrimalSliceB

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace Lasserre3CyclicSOS

theorem check_mu13_psd : checkDiagDomPSD 1000 basis13 w13 qCols13 mu13 = true := by
  apply checkDiagDomPSD_of_rows 1000 basis13 w13 qCols13 mu13 rows13 check_rows13_eq
  unfold checkDiagDomPSDSlice
  change (rows13_0 ++ rows13_1 ++ rows13_2 ++ rows13_3).all _ = true
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨check_psd_0, check_psd_1⟩, check_psd_2⟩, check_psd_3⟩

private theorem mem_basis13_of_sub_pop2 (T : Nat) (hsub : isSubP 13 T) (hpop : popcountP 13 T ≤ 2) :
    ∃ i < basis13.length, basis13.getD i 0 = T := by
  let bits := (List.range 13).filter (fun i => T.testBit i)
  have hlen : bits.length ≤ 2 := hpop
  have hbits_sub : ∀ x ∈ bits, x < 13 ∧ T.testBit x = true := by
    intro x hx
    rw [List.mem_filter, List.mem_range] at hx
    exact hx
  have hT_eq : T = bits.foldl (fun m x => m ||| (1 <<< x)) 0 := by
    have hfold_bit : ∀ (L : List Nat) (acc i : Nat),
        (L.foldl (fun m x => m ||| (1 <<< x)) acc).testBit i = (acc.testBit i || L.any (fun x => x == i)) := by
      intro L
      induction L with
      | nil => intro acc i; simp
      | cons y ys ih =>
        intro acc i
        rw [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        have hbeq : decide (y = i) = (y == i) := by
          by_cases h : y = i
          · subst h; simp
          · rw [decide_eq_false h, beq_false_of_ne h]
        rw [hbeq, Bool.or_assoc]
    apply Nat.eq_of_testBit_eq; intro i
    rw [hfold_bit, Nat.zero_testBit, Bool.false_or]
    cases hTi : T.testBit i with
    | true =>
      symm; rw [List.any_eq_true]
      refine ⟨i, ?_, beq_self_eq_true i⟩
      rw [List.mem_filter, List.mem_range]
      exact ⟨hsub i hTi, hTi⟩
    | false =>
      cases hany : bits.any (fun x => x == i) with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at hany
        obtain ⟨x, hx, hxi⟩ := hany
        have heq := beq_iff_eq.mp hxi; subst heq
        have := (hbits_sub x hx).2
        rw [hTi] at this; exact Bool.noConfusion this
  have hnod : bits.Nodup := (nodup_range 13).filter _
  have hcov0 : (List.range basis13.length).any (fun i => basis13.getD i 0 == 0) = true := rfl
  have hcov1 : (List.range 13).all (fun a => (List.range basis13.length).any (fun i => basis13.getD i 0 == (1 <<< a))) = true := rfl
  have hcov2 : (List.range 13).all (fun a => (List.range 13).all (fun b =>
      if a == b then true else (List.range basis13.length).any (fun i => basis13.getD i 0 == ((1 <<< a) ||| (1 <<< b))))) = true := rfl
  cases hbits_eq : bits with
  | nil =>
    rw [hbits_eq] at hT_eq; simp at hT_eq; subst hT_eq
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hcov0
    exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp heq⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hbits_eq] at hT_eq; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at hT_eq
      have ha13 : a < 13 := (hbits_sub a (by rw [hbits_eq]; exact List.mem_cons_self ..)).1
      have h1 := (List.all_eq_true.mp hcov1) a (List.mem_range.mpr ha13)
      obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h1
      exact ⟨i, List.mem_range.mp hi, by rw [beq_iff_eq.mp heq, ← hT_eq]⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rw [hbits_eq] at hT_eq; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at hT_eq
        have ha13 : a < 13 := (hbits_sub a (by rw [hbits_eq]; exact List.mem_cons_self ..)).1
        have hb13 : b < 13 := (hbits_sub b (by rw [hbits_eq]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))).1
        have hab : a ≠ b := by
          rw [hbits_eq, List.nodup_cons] at hnod
          intro heq; subst heq; exact hnod.1 (List.mem_cons_self ..)
        have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcov2) a (List.mem_range.mpr ha13))) b (List.mem_range.mpr hb13)
        rw [beq_false_of_ne hab] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h1
        exact ⟨i, List.mem_range.mp hi, by rw [beq_iff_eq.mp heq, ← hT_eq]⟩
      | cons c rest3 =>
        rw [hbits_eq] at hlen; simp at hlen

theorem mu13_feasible : CyclicLasserrePos 13 2 10000 mu13 where
  D_pos := by omega
  norm := rfl
  ap3_zero := fun S hS => lookupIntTree_ap3_zero mu13Tree S check_mu13_tree (has3APMod13B_of_has3APMod hS)
  bounds := fun S _ _ => lookupIntTree_bounds (by omega) mu13Tree S check_mu13_tree
  sos := by
    intro poly hpoly
    have hbasis_nodup : basis13.Nodup := by decide
    let cVec : Nat → Int := fun i =>
      sumList poly (fun ct => if ct.2 == basis13.getD i 0 then ct.1 else 0)
    have hsum_eq : ∀ (f : Nat → Int),
        sumList poly (fun ct => ct.1 * f ct.2) =
        sumList (List.range basis13.length) (fun i => cVec i * f (basis13.getD i 0)) := by
      intro f
      have h1 : ∀ i ∈ List.range basis13.length,
          cVec i * f (basis13.getD i 0) =
          sumList poly (fun ct => if ct.2 == basis13.getD i 0 then ct.1 * f ct.2 else 0) := by
        intro i _
        dsimp only [cVec]
        rw [← sumList_mul_right]
        apply sumList_congr; intro ct _
        cases hEq : (ct.2 == basis13.getD i 0) with
        | false => simp
        | true => simp [beq_iff_eq.mp hEq]
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro ct hct
      obtain ⟨i0, hi0, hbi0⟩ := mem_basis13_of_sub_pop2 ct.2 (hpoly ct hct).1 (hpoly ct hct).2
      have huniq : ∀ j < basis13.length, basis13.getD j 0 = ct.2 → j = i0 := by
        intro j hj hbj
        rw [← hbi0] at hbj
        have h1' : basis13[j] = basis13[i0] := by
          rw [list_getD_eq_getElem _ _ _ hj, list_getD_eq_getElem _ _ _ hi0] at hbj
          exact hbj
        have hnod_inj : ∀ {L : List Nat}, L.Nodup → ∀ {a b : Nat} (ha : a < L.length) (hb : b < L.length), L[a] = L[b] → a = b := by
          intro L
          induction L with
          | nil => intro _ _ _ ha; simp at ha
          | cons z zs ih =>
            intro hnd a b ha hb heq
            rw [List.nodup_cons] at hnd
            cases a with
            | zero =>
              cases b with
              | zero => rfl
              | succ b' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                exact False.elim (hnd.1 (heq ▸ List.getElem_mem _))
            | succ a' =>
              cases b with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
                exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem _))
              | succ b' =>
                simp only [List.getElem_cons_succ] at heq
                exact congrArg Nat.succ (ih hnd.2 (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq)
        exact hnod_inj hbasis_nodup hj hi0 h1'
      have hpick : ∀ k : Nat, i0 < k → k ≤ basis13.length →
          sumList (List.range k) (fun i => if ct.2 == basis13.getD i 0 then ct.1 * f ct.2 else 0) = ct.1 * f ct.2 := by
        intro k
        induction k with
        | zero => intro h _; omega
        | succ m ih =>
          intro hlt hle
          rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
          by_cases hmi : m = i0
          · subst hmi
            have hzero : sumList (List.range m) (fun i => if ct.2 == basis13.getD i 0 then ct.1 * f ct.2 else 0) = 0 := by
              apply sumList_eq_zero; intro i hi
              have hi' : i < m := List.mem_range.mp hi
              have hne : ct.2 ≠ basis13.getD i 0 := fun heq => by have := huniq i (by omega) heq.symm; omega
              rw [beq_false_of_ne hne]; simp
            rw [hzero, Int.zero_add, hbi0, beq_self_eq_true]; simp
          · have hne : ct.2 ≠ basis13.getD m 0 := fun heq => hmi (huniq m (by omega) heq.symm)
            rw [ih (by omega) (by omega), beq_false_of_ne hne]; simp
      exact (hpick basis13.length hi0 (Nat.le_refl _)).symm
    have hquad_eq : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * mu13 (ct1.2 ||| ct2.2))) =
        sumList (List.range basis13.length) (fun i =>
          sumList (List.range basis13.length) (fun j =>
            cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0))) := by
      have h1 : ∀ ct1 : Int × Nat,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * mu13 (ct1.2 ||| ct2.2)) =
          ct1.1 * sumList (List.range basis13.length) (fun j => cVec j * mu13 (ct1.2 ||| basis13.getD j 0)) := by
        intro ct1
        have ha : sumList poly (fun ct2 => ct1.1 * ct2.1 * mu13 (ct1.2 ||| ct2.2)) =
            ct1.1 * sumList poly (fun ct2 => ct2.1 * mu13 (ct1.2 ||| ct2.2)) := by
          rw [← sumList_mul_left]; apply sumList_congr; intro ct2 _; simp [Int.mul_assoc]
        rw [ha, hsum_eq (fun s => mu13 (ct1.2 ||| s))]
      rw [sumList_congr (fun ct1 _ => h1 ct1), hsum_eq (fun s => sumList (List.range basis13.length) (fun j => cVec j * mu13 (s ||| basis13.getD j 0)))]
      apply sumList_congr; intro i _
      rw [← sumList_mul_left]
      apply sumList_congr; intro j _; simp [Int.mul_assoc]
    rw [hquad_eq]
    let u : Nat → Int := fun i => (4 / w13.getD i 0) * cVec i
    have hwu : ∀ i < basis13.length, w13.getD i 0 * u i = 4 * cVec i := by
      intro i hi
      have h := (List.all_eq_true.mp check_w13_div) i (List.mem_range.mpr hi)
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      dsimp only [u]
      rcases h with (h1 | h2) | h4
      · rw [h1]; omega
      · rw [h2]; omega
      · rw [h4]; omega
    have hqlen : ∀ i < basis13.length, (qCols13.getD i []).length ≤ basis13.length := by
      intro i hi
      exact of_decide_eq_true ((List.all_eq_true.mp check_qCols13_len) i (List.mem_range.mpr hi))
    have hpsd := checkDiagDomPSD_sound 1000 basis13 w13 qCols13 mu13 (by omega) hqlen check_mu13_psd u
    have h16 : sumList (List.range basis13.length) (fun i =>
        sumList (List.range basis13.length) (fun j =>
          u i * u j * (w13.getD i 0 * w13.getD j 0 * mu13 (basis13.getD i 0 ||| basis13.getD j 0)))) =
        16 * sumList (List.range basis13.length) (fun i =>
          sumList (List.range basis13.length) (fun j =>
            cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0))) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro i hi
      rw [← sumList_mul_left]
      apply sumList_congr; intro j hj
      have hi' := hwu i (List.mem_range.mp hi)
      have hj' := hwu j (List.mem_range.mp hj)
      have h1 : u i * u j * (w13.getD i 0 * w13.getD j 0 * mu13 (basis13.getD i 0 ||| basis13.getD j 0)) =
          (w13.getD i 0 * u i) * (w13.getD j 0 * u j) * mu13 (basis13.getD i 0 ||| basis13.getD j 0) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [h1, hi', hj']
      have h4 : (4 : Int) * 4 = 16 := rfl
      calc (4 * cVec i) * (4 * cVec j) * mu13 (basis13.getD i 0 ||| basis13.getD j 0)
          = (4 * 4) * (cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0)) := by
            rw [Int.mul_assoc 4 (cVec i), Int.mul_left_comm (cVec i) 4 (cVec j), ← Int.mul_assoc 4 4, Int.mul_assoc (4 * 4)]
        _ = 16 * (cVec i * cVec j * mu13 (basis13.getD i 0 ||| basis13.getD j 0)) := by
            rw [h4]
    rw [h16] at hpsd
    omega

theorem mu13_obj : sumList (List.range 13) (fun x => mu13 (1 <<< x)) = 40859 := rfl

theorem l2_lower_Z13 :
    ∃ μ : Nat → Int, CyclicLasserrePos 13 2 10000 μ ∧
      sumList (List.range 13) (fun x => μ (1 <<< x)) = 40859 :=
  ⟨mu13, mu13_feasible, mu13_obj⟩

theorem tamper_mu13_psd_perturbation_rejected :
    checkDiagDomPSDSlice 1000 rows13 rows13_0 (fun S => if S == 0 then 0 else mu13 S) = false := rfl

end Lasserre3CyclicSOS
