import Lasserre3Theory

/-!
# Interval Lasserre certificates

We check polynomial identities on all progression-free point evaluations.
Descending triangular elimination then extends each identity to arbitrary
moments vanishing on forbidden supports. The elimination coefficients can
be negative. Only the original Lasserre functional is assumed positive
on the squares used in the certificate.
-/

set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

namespace Lasserre3CyclicSOS

def has3APInterval (p S : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + 2*d < p ∧ S.testBit a = true ∧
    S.testBit (a+d) = true ∧ S.testBit (a+2*d) = true

structure IntervalLasserre (p r : Nat) (D : Int) (μ : Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ 0 = D
  ap3_zero : ∀ S, has3APInterval p S → μ S = 0
  sos : ∀ poly : List (Int × Nat),
    (∀ ct ∈ poly, isSubP p ct.2 ∧ popcountP p ct.2 ≤ r) →
    0 ≤ sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * μ (ct1.2 ||| ct2.2)))

def has3APIntervalB (p S : Nat) : Bool :=
  (List.range p).any fun a => S.testBit a && (List.range p).any fun d =>
    decide (0 < d ∧ a + 2*d < p) && S.testBit (a+d) && S.testBit (a+2*d)

theorem has3APIntervalB_iff (p S : Nat) :
    has3APIntervalB p S = true ↔ has3APInterval p S := by
  simp only [has3APIntervalB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, ha, d, _, ⟨⟨hd, hp⟩, hb⟩, hc⟩
    exact ⟨a,d,hd,hp,ha,hb,hc⟩
  · rintro ⟨a,d,hd,hp,ha,hb,hc⟩
    exact ⟨a, by omega, ha, d, by omega, ⟨⟨hd,hp⟩,hb⟩, hc⟩

private theorem indicator_zero_iv {p A : Nat} (hf : ¬ has3APInterval p A)
    (S : Nat) (h : has3APInterval p S) : indicator A S = 0 := by
  obtain ⟨a,d,hd,hp,ha,hb,hc⟩ := h
  unfold indicator
  split
  · rename_i hsub
    have hbit : ∀ i, S.testBit i = true → A.testBit i = true := by
      intro i hi
      have h0 := congrArg (fun x => x.testBit i) (beq_iff_eq.mp hsub)
      rw [Nat.testBit_and, hi, Bool.true_and] at h0
      exact h0
    exact False.elim (hf ⟨a,d,hd,hp,hbit a ha,hbit _ hb,hbit _ hc⟩)
  · rfl

/-- Lift a linear identity on point evaluations by descending mask elimination.
At stage k all masks from k up to 2^p have already been eliminated. -/
private theorem iv_lift (p : Nat) (F : (Nat → Int) → Prop)
    (hzero : ∀ μ, (∀ S < 2^p, μ S = 0) → F μ)
    (hadd : ∀ μ ν c, F μ → F ν → F (fun S => μ S + c * ν S))
    (hpt : ∀ A < 2^p, ¬ has3APInterval p A → F (indicator A))
    (μ : Nat → Int) (hz : ∀ S, has3APInterval p S → μ S = 0) : F μ := by
  suffices aux : ∀ k ≤ 2^p, ∀ m : Nat → Int,
      (∀ S, has3APInterval p S → m S = 0) →
      (∀ S < 2^p, k ≤ S → m S = 0) → F m from
    aux (2^p) (Nat.le_refl _) μ hz (by intros; omega)
  intro k
  induction k with
  | zero =>
    intro _ m _ h
    exact hzero m (fun S hs => h S hs (Nat.zero_le _))
  | succ k ih =>
    intro hk m hm hh
    by_cases hbad : has3APInterval p k
    · apply ih (by omega) m hm
      intro S hS hs
      by_cases he : S = k
      · exact he.symm ▸ hm _ hbad
      · exact hh _ hS (by omega)
    let m' := fun S => m S - m k * indicator k S
    have h' : F m' := by
      apply ih (by omega)
      · intro S hS
        simp [m', hm _ hS, indicator_zero_iv hbad _ hS]
      · intro S hS hs
        by_cases he : S = k
        · subst S; simp [m', indicator]
        · have hne : S &&& k ≠ S := by
            have : S &&& k ≤ k := Nat.and_le_right
            omega
          simp [m', indicator, hne, hh _ hS (by omega)]
    have he : (fun S => m' S + m k * indicator k S) = m := by
      funext S
      simp [m']
    exact he ▸ hadd _ _ (m k) h' (hpt k (by omega) hbad)

-- The bit-mask factorization is the interval analogue of the base module's
-- private sub_union_iff and indicator_feasible lemmas.
private theorem iv_union_iff (T1 T2 A : Nat) :
    ((T1 ||| T2) &&& A == (T1 ||| T2)) = ((T1 &&& A == T1) && (T2 &&& A == T2)) := by
  cases h : ((T1 ||| T2) &&& A == (T1 ||| T2)) with
  | true =>
    have heq := beq_iff_eq.mp h
    have h1 : (T1 &&& A) = T1 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) heq
      rw [Nat.testBit_and, Nat.testBit_or] at hi
      rw [Nat.testBit_and]
      cases hT1 : T1.testBit i <;> simp [hT1] at hi ⊢
      exact hi
    have h2 : (T2 &&& A) = T2 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) heq
      rw [Nat.testBit_and, Nat.testBit_or] at hi
      rw [Nat.testBit_and]
      cases hT2 : T2.testBit i <;> simp [hT2] at hi ⊢
      exact hi
    rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]; rfl
  | false =>
    cases h1 : (T1 &&& A == T1) with
    | false => rfl
    | true =>
      cases h2 : (T2 &&& A == T2) with
      | false => rfl
      | true =>
        exfalso
        have e1 := beq_iff_eq.mp h1
        have e2 := beq_iff_eq.mp h2
        have e12 : ((T1 ||| T2) &&& A) = (T1 ||| T2) := by
          apply Nat.eq_of_testBit_eq; intro i
          have i1 := congrArg (fun x => x.testBit i) e1
          have i2 := congrArg (fun x => x.testBit i) e2
          rw [Nat.testBit_and] at i1 i2
          rw [Nat.testBit_and, Nat.testBit_or]
          cases hT1 : T1.testBit i <;> cases hT2 : T2.testBit i <;> simp [hT1, hT2] at i1 i2 ⊢
          · exact i2
          · exact i1
          · exact i1
        rw [beq_iff_eq.mpr e12] at h; exact Bool.noConfusion h


private abbrev IPoly := List (Int × Nat)
private abbrev ICert := List (Int × IPoly)
private def ivSquare (poly : IPoly) (μ : Nat → Int) : Int :=
  sumList poly (fun x => sumList poly (fun y => x.1 * y.1 * μ (x.2 ||| y.2)))

private def ivValue (poly : IPoly) (A : Nat) : Int :=
  sumList poly (fun x => x.1 * indicator A x.2)

private theorem ivSquare_factor (poly : IPoly) (A : Nat) :
    ivSquare poly (indicator A) = ivValue poly A * ivValue poly A := by
    have hfac : sumList poly (fun ct1 => sumList poly (fun ct2 => ct1.1 * ct2.1 * indicator A (ct1.2 ||| ct2.2))) =
        (sumList poly (fun ct => ct.1 * indicator A ct.2)) * (sumList poly (fun ct => ct.1 * indicator A ct.2)) := by
      have h1 : ∀ ct1 : Int × Nat,
          sumList poly (fun ct2 => ct1.1 * ct2.1 * indicator A (ct1.2 ||| ct2.2)) =
            (ct1.1 * indicator A ct1.2) * sumList poly (fun ct2 => ct2.1 * indicator A ct2.2) := by
        intro ct1
        rw [← sumList_mul_left]
        apply sumList_congr
        intro ct2 _
        simp only [indicator, iv_union_iff]
        cases (ct1.2 &&& A == ct1.2) <;> cases (ct2.2 &&& A == ct2.2) <;> simp
      rw [sumList_congr (fun ct1 _ => h1 ct1), sumList_mul_right]
    exact hfac

theorem indicator_feasible_interval (p r A : Nat) (hf : ¬ has3APInterval p A) :
    IntervalLasserre p r 1 (indicator A) where
  D_pos := by decide
  norm := by simp [indicator]
  ap3_zero := indicator_zero_iv hf
  sos := by
    intro poly _
    change 0 ≤ ivSquare poly (indicator A)
    rw [ivSquare_factor]
    cases ivValue poly A with
    | ofNat n => exact Int.natCast_nonneg (n * n)
    | negSucc n =>
      change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
      exact Int.natCast_nonneg _

private def ivEval (Q : ICert) (μ : Nat → Int) : Int :=
  sumList Q (fun q => q.1 * ivSquare q.2 μ)

private def ivObj (p : Nat) (μ : Nat → Int) : Int :=
  sumList (List.range p) (fun i => μ (1 <<< i))

private theorem ivEval_linear (Q : ICert) (μ ν : Nat → Int) (c : Int) :
    ivEval Q (fun S => μ S + c * ν S) = ivEval Q μ + c * ivEval Q ν := by
  have hmul : ∀ a b : Int, a * (c * b) = c * (a * b) := fun _ _ => Int.mul_left_comm ..
  unfold ivEval ivSquare
  rw [← sumList_mul_left, ← sumList_add]
  apply sumList_congr
  intro q _
  have he : ∀ a : Int × Nat,
      sumList q.2 (fun b => a.1 * b.1 * (μ (a.2 ||| b.2) + c * ν (a.2 ||| b.2))) =
        sumList q.2 (fun b => a.1 * b.1 * μ (a.2 ||| b.2)) +
        c * sumList q.2 (fun b => a.1 * b.1 * ν (a.2 ||| b.2)) := by
    intro a
    rw [← sumList_mul_left, ← sumList_add]
    apply sumList_congr
    intro b _
    rw [Int.mul_add, hmul]
  rw [sumList_congr (fun a _ => he a), sumList_add, sumList_mul_left, Int.mul_add, hmul]

private def ivCheck (p r : Nat) (bound scale : Int) (Q : ICert) : Bool :=
  (Q.all fun q => decide (0 ≤ q.1) && q.2.all fun t =>
    decide (t.2 < 2^p ∧ popcountP p t.2 ≤ r)) &&
  (List.range (2^p)).all fun A =>
    has3APIntervalB p A ||
    (sumList Q (fun q => q.1 * (ivValue q.2 A * ivValue q.2 A)) ==
      scale * (bound - (popcountP p A : Int)))

private theorem ivCheck_sound (p r : Nat) (bound scale : Int) (Q : ICert)
    (hscale : 0 < scale) (hchk : ivCheck p r bound scale Q = true)
    (D : Int) (μ : Nat → Int) (h : IntervalLasserre p r D μ) :
    sumList (List.range p) (fun x => μ (1 <<< x)) ≤ bound * D := by
  simp only [ivCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, has3APIntervalB_iff, List.mem_range] at hchk
  have hPoly := hchk.1
  have he : ivEval Q μ = scale * (bound * μ 0 - ivObj p μ) := by
    refine iv_lift p (fun m => ivEval Q m = scale * (bound * m 0 - ivObj p m)) ?_ ?_ ?_ μ h.ap3_zero
    · intro m hm
      have hq : ivEval Q m = 0 := by
        apply sumList_eq_zero
        intro q hq
        have hz : ivSquare q.2 m = 0 := by
          apply sumList_eq_zero
          intro a ha
          apply sumList_eq_zero
          intro b hb
          have hU : a.2 ||| b.2 < 2^p :=
            Nat.or_lt_two_pow ((hPoly _ hq).2 _ ha).1 ((hPoly _ hq).2 _ hb).1
          rw [hm _ hU, Int.mul_zero]
        rw [hz, Int.mul_zero]
      have ho : ivObj p m = 0 := by
        apply sumList_eq_zero
        intro i hi
        apply hm
        rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi)
      rw [hq, hm 0 (Nat.two_pow_pos _), ho]
      simp
    · intro m n c hm hn
      have ho : ivObj p (fun S => m S + c * n S) = ivObj p m + c * ivObj p n := by
        simp only [ivObj, sumList_add, sumList_mul_left]
      rw [ivEval_linear, hm, hn, ho, Int.mul_add bound, Int.mul_left_comm bound c,
        Int.mul_left_comm c scale, ← Int.mul_add]
      congr 1
      rw [Int.mul_sub c]
      omega
    · intro A hA hf
      have hi := (hchk.2 _ hA).resolve_left hf
      simp only [ivEval, ivSquare_factor, ivObj, indicator_obj]
      have h0 : indicator A 0 = 1 := by simp [indicator]
      rw [h0, Int.mul_one]
      exact hi
  have hpos : 0 ≤ ivEval Q μ := by
    apply sumList_nonneg
    intro q hq
    apply Int.mul_nonneg (hPoly _ hq).1
    apply h.sos
    intro a ha
    have hv := (hPoly _ hq).2 a ha
    exact ⟨isSubP_of_isSubPB (by simpa [isSubPB, Nat.one_shiftLeft] using hv.1), hv.2⟩
  rw [he, h.norm] at hpos
  change ivObj p μ ≤ bound * D
  apply Int.le_of_not_gt
  intro hbad
  have hneg := Int.mul_neg_of_pos_of_neg hscale (show bound * D - ivObj p μ < 0 by omega)
  omega

/-- Elementary symmetric polynomial of degree k on eight sites, scaled by c. -/
private def shell8 (c : Int) (k : Nat) : IPoly :=
  ((List.range 256).filter (fun S => popcountP 8 S == k)).map (fun S => (c,S))

/- Let s be the number of occupied sites. On the AP-free cube s ≤ 4 and
   96(4-s) = (4-s)^2 ((2s^2-5s)^2 + (2s-3)^2 + 7s^2 + 15).
   We expand in the basis e_k = choose(s,k) and check the identity directly.
   No symmetry assumption on the input moments is necessary. -/
private def cert8 : ICert :=
  [(1, shell8 (-9) 1 ++ shell8 14 2 ++ shell8 (-12) 3),
   (1, [(-12,0)] ++ shell8 9 1 ++ shell8 (-4) 2),
   (7, shell8 3 1 ++ shell8 (-2) 2),
   (15, [(4,0)] ++ shell8 (-1) 1)]

private theorem ivCheck8 : ivCheck 8 3 4 96 cert8 = true := by decide +kernel

theorem l3_upper_interval8 (D : Int) (μ : Nat → Int) (h : IntervalLasserre 8 3 D μ) :
    sumList (List.range 8) (fun x => μ (1 <<< x)) ≤ 4 * D :=
  ivCheck_sound 8 3 4 96 cert8 (by decide) ivCheck8 D μ h

/-- The set {0,1,3,4} attains the upper bound at every level at least three. -/
theorem l3_attained_interval8 (r : Nat) :
    IntervalLasserre 8 r 1 (indicator 27) ∧
    sumList (List.range 8) (fun x => indicator 27 (1 <<< x)) = 4 := by
  refine ⟨indicator_feasible_interval _ _ _ ?_, by decide⟩
  rw [← has3APIntervalB_iff]
  decide

/-! ## Minimality

For lengths at most six, partition into consecutive triples and singletons.
The two squares on each triple certify 2 - x - y - z modulo xyz = 0.
For seven sites let t = x_3. On t = 0 use the outer triples. On t = 1 use
the matching {1,2}, {4,5}, {0,6}. Every matched pair together with 3 is a
progression. Thus t times its quadratic monomial is zero and the two
conditional certificates still have degree at most two before squaring.
-/

private def singleCert (a : Nat) : ICert :=
  [(1, [(1,0), (-1,1 <<< a)])]

private def tripleCert (a : Nat) : ICert :=
  let x := 1 <<< a
  let y := 1 <<< (a+1)
  let z := 1 <<< (a+2)
  [(1, [(-1,0), (1,x), (1,y ||| z)]),
   (1, [(-1,0), (1,y), (1,z), (-1,y ||| z)])]

private def cert7 : ICert :=
  [(1, [(-1,0), (1,1), (1,8), (-1,9), (1,6)]),
   (1, [(-1,0), (1,2), (1,4), (1,8), (-1,10), (-1,12), (-1,6)]),
   (1, [(-1,0), (1,64), (1,8), (-1,72), (1,48)]),
   (1, [(-1,0), (1,32), (1,16), (1,8), (-1,40), (-1,24), (-1,48)]),
   (1, [(1,8), (-1,10), (-1,12)]),
   (1, [(1,8), (-1,24), (-1,40)]),
   (1, [(1,8), (-1,9), (-1,72)])]

private def shortCert : Nat → ICert
  | 1 => singleCert 0
  | 2 => singleCert 0 ++ singleCert 1
  | 3 => tripleCert 0
  | 4 => tripleCert 0 ++ singleCert 3
  | 5 => tripleCert 0 ++ singleCert 3 ++ singleCert 4
  | 6 => tripleCert 0 ++ tripleCert 3
  | 7 => cert7
  | _ => []

/-- Restrict the witness {0,1,3,4} to the given prefix. -/
def shortMask (p : Nat) : Nat := 27 % 2^p

private theorem shortCheck : (List.range 8).all (fun p =>
    (!has3APIntervalB p (shortMask p)) &&
    ivCheck p 2 (popcountP p (shortMask p)) 1 (shortCert p)) = true := by
  decide +kernel

/-- Every shorter interval has an integral witness at level three, with
all moments in [0,1], attaining an unrestricted level-two upper bound. -/
theorem no_separation_before_eight (p : Nat) (hp : p < 8) :
    IntervalLasserre p 3 1 (indicator (shortMask p)) ∧
    (∀ S, 0 ≤ indicator (shortMask p) S ∧ indicator (shortMask p) S ≤ 1) ∧
    (∀ (D : Int) (μ : Nat → Int), IntervalLasserre p 2 D μ →
      sumList (List.range p) (fun x => μ (1 <<< x)) ≤
        sumList (List.range p) (fun x => indicator (shortMask p) (1 <<< x)) * D) := by
  have h := List.all_eq_true.mp shortCheck p (List.mem_range.mpr hp)
  rw [Bool.and_eq_true] at h
  refine ⟨indicator_feasible_interval _ _ _ ?_, ?_, ?_⟩
  · rw [← has3APIntervalB_iff]
    intro bad
    have h0 := h.1
    rw [bad] at h0
    contradiction
  · intro S
    unfold indicator
    split <;> omega
  · intro D μ hm
    rw [indicator_obj]
    exact ivCheck_sound p 2 _ 1 (shortCert p) (by decide) h.2 D μ hm

end Lasserre3CyclicSOS
