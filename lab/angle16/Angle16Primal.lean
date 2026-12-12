import Lasserre3Theory

/-! Degree-two moment certificates for angle 16. Adapted from the Atlas Z13 proof. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lasserre3CyclicSOS
namespace Angle16

def checkTree (bad : Nat → Bool) (D : Int) : IntTree → Bool
  | .leaf => true
  | .node k v l r =>
      decide (0 ≤ v) && decide (v ≤ D) && !bad k &&
      checkTree bad D l && checkTree bad D r

theorem tree_bounds {bad : Nat → Bool} {D : Int} (hD : 0 ≤ D) :
    ∀ (t : IntTree) (x : Nat), checkTree bad D t = true → 0 ≤ lookupIntTree t x ∧ lookupIntTree t x ≤ D
  | .leaf, _, _ => ⟨Int.le_refl 0, hD⟩
  | .node k v l r, x, h => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupIntTree
    split
    · exact ⟨h.1.1.1.1, h.1.1.1.2⟩
    · split
      · exact tree_bounds hD l x h.1.2
      · exact tree_bounds hD r x h.2

theorem tree_zero {bad : Nat → Bool} {D : Int} :
    ∀ (t : IntTree) (x : Nat), checkTree bad D t = true → bad x = true → lookupIntTree t x = 0
  | .leaf, _, _, _ => rfl
  | .node k v l r, x, h, hap => by
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold lookupIntTree
    split
    · rename_i heq
      have hxk : x = k := beq_iff_eq.mp heq
      subst hxk; rw [hap] at h; exact False.elim (Bool.noConfusion h.1.1.2)
    · split
      · exact tree_zero l x h.1.2 hap
      · exact tree_zero r x h.2 hap

private theorem mem_basis_of_sub_pop2 (p : Nat) (basis : List Nat)
    (hcov0 : (List.range basis.length).any (fun i => basis.getD i 0 == 0) = true)
    (hcov1 : (List.range p).all (fun a => (List.range basis.length).any (fun i => basis.getD i 0 == (1 <<< a))) = true)
    (hcov2 : (List.range p).all (fun a => (List.range p).all (fun b =>
      if a == b then true else (List.range basis.length).any (fun i => basis.getD i 0 == ((1 <<< a) ||| (1 <<< b))))) = true)
    (T : Nat) (hsub : isSubP p T) (hpop : popcountP p T ≤ 2) :
    ∃ i < basis.length, basis.getD i 0 = T := by
  let bits := (List.range p).filter (fun i => T.testBit i)
  have hlen : bits.length ≤ 2 := hpop
  have hbits_sub : ∀ x ∈ bits, x < p ∧ T.testBit x = true := by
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
  have hnod : bits.Nodup := (nodup_range p).filter _
  cases hbits_eq : bits with
  | nil =>
    rw [hbits_eq] at hT_eq; simp at hT_eq; subst hT_eq
    obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp hcov0
    exact ⟨i, List.mem_range.mp hi, beq_iff_eq.mp heq⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hbits_eq] at hT_eq; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at hT_eq
      have hap : a < p := (hbits_sub a (by rw [hbits_eq]; exact List.mem_cons_self ..)).1
      have h1 := (List.all_eq_true.mp hcov1) a (List.mem_range.mpr hap)
      obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h1
      exact ⟨i, List.mem_range.mp hi, by rw [beq_iff_eq.mp heq, ← hT_eq]⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rw [hbits_eq] at hT_eq; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at hT_eq
        have hap : a < p := (hbits_sub a (by rw [hbits_eq]; exact List.mem_cons_self ..)).1
        have hbp : b < p := (hbits_sub b (by rw [hbits_eq]; exact List.mem_cons_of_mem a (List.mem_cons_self ..))).1
        have hab : a ≠ b := by
          rw [hbits_eq, List.nodup_cons] at hnod
          intro heq; subst heq; exact hnod.1 (List.mem_cons_self ..)
        have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcov2) a (List.mem_range.mpr hap))) b (List.mem_range.mpr hbp)
        rw [beq_false_of_ne hab] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨i, hi, heq⟩ := List.any_eq_true.mp h1
        exact ⟨i, List.mem_range.mp hi, by rw [beq_iff_eq.mp heq, ← hT_eq]⟩
      | cons c rest3 =>
        rw [hbits_eq] at hlen; simp at hlen


/-- Turn an exact diagonal-dominance check on a complete basis into positivity
    on every polynomial, including lists with repeated or missing monomials. -/
theorem primal_sos (p : Nat) (basis : List Nat) (μ : Nat → Int)
    (S : Int) (Q : List (List Int))
    (hcov0 : (List.range basis.length).any (fun i => basis.getD i 0 == 0) = true)
    (hcov1 : (List.range p).all (fun a => (List.range basis.length).any (fun i => basis.getD i 0 == (1 <<< a))) = true)
    (hcov2 : (List.range p).all (fun a => (List.range p).all (fun b =>
      if a == b then true else (List.range basis.length).any (fun i => basis.getD i 0 == ((1 <<< a) ||| (1 <<< b))))) = true)
    (hbasis_nodup : basis.Nodup)
    (hS : 0 < S)
    (hqlen : (List.range basis.length).all (fun i => decide ((Q.getD i []).length ≤ basis.length)) = true)
    (hchk : checkDiagDomPSD S basis (List.replicate basis.length 1) Q μ = true) :
    ∀ poly : List (Int × Nat), (∀ ct ∈ poly, isSubP p ct.2 ∧ popcountP p ct.2 ≤ 2) →
      0 ≤ sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) := by
    intro poly hpoly
    let cVec : Nat → Int := fun i =>
      sumList poly (fun ct => if ct.2 == basis.getD i 0 then ct.1 else 0)
    have hsum_eq : ∀ (f : Nat → Int),
        sumList poly (fun ct => ct.1 * f ct.2) =
        sumList (List.range basis.length) (fun i => cVec i * f (basis.getD i 0)) := by
      intro f
      have h1 : ∀ i ∈ List.range basis.length,
          cVec i * f (basis.getD i 0) =
          sumList poly (fun ct => if ct.2 == basis.getD i 0 then ct.1 * f ct.2 else 0) := by
        intro i _
        dsimp only [cVec]
        rw [← sumList_mul_right]
        apply sumList_congr; intro ct _
        cases hEq : (ct.2 == basis.getD i 0) with
        | false => simp
        | true => simp [beq_iff_eq.mp hEq]
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro ct hct
      obtain ⟨i0, hi0, hbi0⟩ := mem_basis_of_sub_pop2 p basis hcov0 hcov1 hcov2 ct.2 (hpoly ct hct).1 (hpoly ct hct).2
      have huniq : ∀ j < basis.length, basis.getD j 0 = ct.2 → j = i0 := by
        intro j hj hbj
        rw [← hbi0] at hbj
        have h1' : basis[j] = basis[i0] := by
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
      have hpick : ∀ k : Nat, i0 < k → k ≤ basis.length →
          sumList (List.range k) (fun i => if ct.2 == basis.getD i 0 then ct.1 * f ct.2 else 0) = ct.1 * f ct.2 := by
        intro k
        induction k with
        | zero => intro h _; omega
        | succ m ih =>
          intro hlt hle
          rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]
          by_cases hmi : m = i0
          · subst hmi
            have hzero : sumList (List.range m) (fun i => if ct.2 == basis.getD i 0 then ct.1 * f ct.2 else 0) = 0 := by
              apply sumList_eq_zero; intro i hi
              have hi' : i < m := List.mem_range.mp hi
              have hne : ct.2 ≠ basis.getD i 0 := fun heq => by have := huniq i (by omega) heq.symm; omega
              rw [beq_false_of_ne hne]; simp
            rw [hzero, Int.zero_add, hbi0, beq_self_eq_true]; simp
          · have hne : ct.2 ≠ basis.getD m 0 := fun heq => hmi (huniq m (by omega) heq.symm)
            rw [ih (by omega) (by omega), beq_false_of_ne hne]; simp
      exact (hpick basis.length hi0 (Nat.le_refl _)).symm
    have hquad_eq : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2))) =
        sumList (List.range basis.length) (fun i =>
          sumList (List.range basis.length) (fun j =>
            cVec i * cVec j * μ (basis.getD i 0 ||| basis.getD j 0))) := by
      have h1 : ∀ ct1 : Int × Nat,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2)) =
          ct1.1 * sumList (List.range basis.length) (fun j => cVec j * μ (ct1.2 ||| basis.getD j 0)) := by
        intro ct1
        have ha : sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2)) =
            ct1.1 * sumList poly (fun ct2 => ct2.1 * μ (ct1.2 ||| ct2.2)) := by
          rw [← sumList_mul_left]; apply sumList_congr; intro ct2 _; simp [Int.mul_assoc]
        rw [ha, hsum_eq (fun s => μ (ct1.2 ||| s))]
      rw [sumList_congr (fun ct1 _ => h1 ct1), hsum_eq (fun s => sumList (List.range basis.length) (fun j => cVec j * μ (s ||| basis.getD j 0)))]
      apply sumList_congr; intro i _
      rw [← sumList_mul_left]
      apply sumList_congr; intro j _; simp [Int.mul_assoc]
    rw [hquad_eq]
    have hq : ∀ i < basis.length, (Q.getD i []).length ≤ basis.length := by
      intro i hi
      exact of_decide_eq_true (List.all_eq_true.mp hqlen i (List.mem_range.mpr hi))
    have h := checkDiagDomPSD_sound S basis (List.replicate basis.length 1) Q μ hS hq hchk cVec
    have hw : ∀ i ∈ List.range basis.length, (List.replicate basis.length (1 : Int)).getD i 0 = 1 := by
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [list_getD_eq_getElem _ _ _ (by simpa using hi')]
      simp
    apply Int.le_trans h
    apply sumList_le
    intro i hi
    apply sumList_le
    intro j hj
    rw [hw i hi, hw j hj, Int.one_mul, Int.one_mul]
    exact Int.le_refl _
end Angle16
