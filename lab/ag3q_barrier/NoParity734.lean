import NoCertificate734

/-! The same pattern witness rules out the parity-affine checker. -/

namespace AG3Q.Barrier

/-- Only the five global coefficients and the local rows occur in eval. -/
def embed (a : PACert) : DPCert :=
  ⟨19,734,19*a.ac+734*a.dc,a.gsq,a.h0,a.h1,a.h2,[],[],a.inner⟩

def PAweight (a : PACert) (i x : Nat) : Int :=
  if i = 0 then a.ac + a.dc * ((37+x : Nat) : Int) else nuPA a i (37+x)

structure PAValid (a : PACert) : Prop where
  pen : ∀ i, 1 ≤ i → i ≤ 19 →
    0 ≤ getInt a.gpp (i-1) ∧
    (getInt a.gpp (i-1) ≠ 0 → (734 + 19*i)%2 = 1) ∧
    20 * getInt a.ap (i-1) + ((734+19*i : Nat) : Int) * getInt a.dp (i-1) +
      19 * getInt a.gpp (i-1) ≤ price (embed a) i
  row : ∀ x < 32,
    checkInnerRow 19 734 (37+x) (fun i => nuPA a i (37+x)) (planeRow (embed a) x) = true ∧
    0 ≤ a.ac + a.dc * ((37+x : Nat) : Int) + a.gsq * (((37+x)*(37+x-1) : Nat) : Int) +
      innerDualVal 19 (37+x) (planeRow (embed a) x)
  negative : dot (globals (embed a)) rhs < 0

theorem pa_extract (a : PACert) (hq : a.q = 19) (hb : a.b = 734)
    (h : checkPACert a = true) : PAValid a := by
  simp only [checkPACert,hq,hb,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,hp⟩,hr⟩,he⟩
  rw [list_all_iff] at hp hr
  refine ⟨?_,?_,he⟩
  · intro i hi hj
    have hv := hp (i-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hi] at hv
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
    refine ⟨hv.1.1,?_,hv.2⟩
    intro hg
    have hh := hv.1.2
    simpa [hg] using hh
  · intro x hx
    have hv := hr x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
    exact hv

theorem pa_coeff (a : PACert) (ha : PAValid a) (x : Nat) (hx : x < 32) :
    0 ≤ (planeRow (embed a) x).2.2.2.1 ∧ 0 ≤ (planeRow (embed a) x).2.2.2.2 ∧
    ∀ i, 1 ≤ i → i ≤ 19 → 37+x+19*37 ≤ 734+19*i →
      dot (planeRow (embed a) x) (points (37+x) i) ≤ nuPA a i (37+x) := by
  have h := (ha.row x hx).1
  simp only [checkInnerRow,Bool.and_eq_true,decide_eq_true_eq,list_all_iff] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro i hi hj ht
  have hv := h.2 (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at hv
  simp only [show ¬(734 + 19*i < 37+x+19*(2*19-1)) by omega, ↓reduceIte,
    decide_eq_true_eq] at hv
  unfold dot points p1 p2
  simp only [Int.mul_one]
  rw [Int.mul_comm (planeRow (embed a) x).2.1,Int.mul_comm (planeRow (embed a) x).2.2.1]
  exact hv

private theorem lifted_sum (xs : List Nat) :
    sumNat (xs.map fun x => 37+x) = 37*xs.length + sumNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.length_cons,sumNat_cons,ih]
    omega

theorem pa_budget (a : PACert) (ha : PAValid a) (t : Block) (hl : legal t = true) :
    sumInt (t.xs.map (PAweight a t.i)) ≤ eval (embed a) (head t.i) := by
  simp only [legal,Bool.and_eq_true,list_all_iff,decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hj,hn⟩,hr⟩,_⟩ := hl
  let ys := t.xs.map (fun x => 37+x)
  have hy : ys.length = t.xs.length := List.length_map _
  have hz : sumNat ys = 37*t.xs.length + sumNat t.xs := lifted_sum _
  unfold head
  rw [eval_slot _ _ (by decide)]
  by_cases hi : t.i = 0
  · simp only [hi,↓reduceIte] at hn hr ⊢
    have hs : sumNat ys = 734 := by omega
    have ht : ys.length = 19 := by omega
    have he : sumInt (t.xs.map (PAweight a 0)) =
        sumInt (ys.map (fun s : Nat => a.ac + a.dc * (s : Int))) := by
      simp only [ys,List.map_map,Function.comp_def]
      apply sumInt_map_eq
      intro x _
      simp [PAweight]
    rw [he,sumInt_map_add,sumInt_map_const,sumInt_map_mul_left,sumInt_map_natCast,hs,ht]
    simp [variables,globals,embed,dot,Int.mul_comm]
  · simp only [hi,↓reduceIte] at hn hr ⊢
    have hip : 1 ≤ t.i := by omega
    have hs : sumNat ys = 734+19*t.i := by omega
    have ht : ys.length = 20 := by omega
    obtain ⟨hg,hodd,hbound⟩ := ha.pen t.i hip hj
    have he : sumInt (t.xs.map (PAweight a t.i)) = sumInt (ys.map (nuPA a t.i)) := by
      simp only [ys,List.map_map,Function.comp_def]
      apply sumInt_map_eq
      intro x _
      simp [PAweight,hi]
    rw [he]
    have hrhs : dot (variables (embed a) 32) (0,0,1,t.i,((t.i*(t.i-1) : Nat) : Int)) =
        price (embed a) t.i := by simp [dot,variables,globals,price,Int.mul_comm]
    rw [hrhs]
    unfold nuPA
    rw [sumInt_map_add,sumInt_map_add,sumInt_map_const,ht,sumInt_map_mul_left,
        sumInt_map_natCast,hs,sumInt_map_ite_odd,Int.mul_comm (getInt a.dp _)]
    apply Int.le_trans _ hbound
    apply Int.add_le_add_left
    by_cases hm : getInt a.gpp (t.i-1) = 0
    · simp [hm]
    · apply Int.mul_le_mul_of_nonneg_right _ hg
      have hct := odd_count_le_pred_of_even_len_odd_sum ys (by rw [ht])
        (by rw [hs]; exact hodd hm)
      omega

theorem pa_linear (a : PACert) (ha : PAValid a) (t : Block) (ht : legal t = true) :
    0 ≤ eval (embed a) (linear t) := by
  have hbudget := pa_budget a ha t ht
  simp only [legal,Bool.and_eq_true,list_all_iff,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hj,_⟩,_⟩,hx⟩ := ht
  unfold linear
  rw [eval_times,eval_plus,eval_total]
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  have hsum := sumInt_map_nonneg t.xs
    (fun x => PAweight a t.i x + eval (embed a) (part t.i x)) (by
      intro x h
      obtain ⟨hs,hu⟩ := hx x h
      have he : variables (embed a) x = planeRow (embed a) x := by
        unfold variables
        rw [ite_eq_right (show x ≠ 32 by omega)]
        rfl
      unfold part PAweight
      by_cases hi : t.i = 0
      · simp only [hi,↓reduceIte]
        rw [eval_plus,eval_slot _ _ (by decide),eval_slot _ _ (by omega),he]
        have hg : dot (variables (embed a) 32) (0,(((37+x)*(37+x-1) : Nat) : Int),0,0,0) =
            a.gsq * (((37+x)*(37+x-1) : Nat) : Int) := by simp [variables,embed,globals,dot]
        rw [hg,← Int.add_assoc]
        exact (ha.row x hs).2
      · simp only [hi,↓reduceIte]
        rw [eval_times,eval_slot _ _ (by omega),he]
        have hb := (pa_coeff a ha x hs).2.2 t.i (by omega) hj (hu.resolve_left hi)
        omega)
  rw [sumInt_map_add] at hsum
  omega

/-- The same 63 blocks obstruct the parity-affine checker. -/
theorem no_pa_certificate_734 (a : PACert) (hq : a.q = 19) (hb : a.b = 734) :
    checkPACert a = false := by
  cases h : checkPACert a with
  | false => rfl
  | true =>
    have ha := pa_extract a hq hb h
    have hz := witness
    simp only [check,Bool.and_eq_true,list_all_iff,decide_eq_true_eq] at hz
    obtain ⟨⟨⟨hd,hl⟩,hg⟩,hf⟩ := hz
    have he := end_negative (embed a) (fun k hk =>
      ⟨(pa_coeff a ha k hk).1,(pa_coeff a ha k hk).2.1⟩) ha.negative _ denominator hd hg hf
    rw [eval_total] at he
    have hp := sumInt_map_nonneg patterns (fun t => eval (embed a) (linear t))
      (fun t ht => pa_linear a ha t (hl t ht))
    exact False.elim ((Int.not_lt_of_ge hp) he)

end AG3Q.Barrier
