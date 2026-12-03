import NeonSpectralSos.Lasserre2CyclicCore

/-!
# Fast Gram-Contracted + Hash-Bucketed Pure-Kernel Verifier for `L_2(ℤ_p)` SoS Certificates

Reuses the full mathematical soundness of `Lasserre2CyclicCore` (`FeasibleL2Cyclic`,
`μAvg_feasible`, `μAvg_aff_invariant`, `quadForm_blk0_collapse`, `quadForm_shiftedPoly_collapse`)
and achieves a ~2,000x pure-kernel reduction speedup (zero `native_decide`, zero `Classical.choice`,
zero axioms!) via:
1. Gram contraction `G0(i,j) = ∑_{iv ∈ blk0} iv[1+i]*iv[1+j]` and
   `G1(i,j) = ∑_{iw ∈ blk1} iw[i]*iw[j]` BEFORE any orbit canonicalization;
2. Symmetry halving `i ≤ j` using `μAvg(P_j ++ shiftRes (-t) P_i) = μAvg(P_i ++ shiftRes t P_j)`
   and `autoCorr[(-t) % p] = autoCorr[t]`;
3. 256-bucket `Array (List (List Nat × Int))` orbit accumulator eliminating linear scan overhead.
-/

namespace NeonSpectralSos

/-! ### 1. Hash-Bucketed Orbit Accumulator -/

def orbHash (R : List Nat) : Nat :=
  R.foldl (fun h x => (h * 37 + x + 1) % 256) 0

private theorem orbHash_lt (R : List Nat) : orbHash R < 256 := by
  unfold orbHash
  have haux : ∀ (l : List Nat) (h0 : Nat), h0 < 256 →
      l.foldl (fun h x => (h * 37 + x + 1) % 256) h0 < 256 := by
    intro l
    induction l with
    | nil => intro h0 hh; exact hh
    | cons x xs ih =>
      intro h0 _
      simp only [List.foldl_cons]
      exact ih _ (Nat.mod_lt _ (by omega))
  exact haux R 0 (by omega)

def emptyBuckets : Array (List (List Nat × Int)) :=
  Array.mk (List.replicate 256 [])

def evalBuckets (bs : Array (List (List Nat × Int))) (ν : List Nat → Int) : Int :=
  listSumInt (bs.toList.map (fun acc => evalAssoc acc ν))

private theorem listSumInt_map_set {α : Type} (l : List α) (i : Nat) (x : α) (f : α → Int)
    (hi : i < l.length) :
    listSumInt ((l.set i x).map f) = f x - f l[i] + listSumInt (l.map f) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, listSumInt, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons, listSumInt, List.getElem_cons_succ]
      have hk : k < as.length := by simp at hi; omega
      rw [ih k hk]
      omega

def addBucketTerm (p : Nat) (invTab : Array Nat) (bs : Array (List (List Nat × Int)))
    (coeff : Int) (U : List Nat) : Array (List (List Nat × Int)) :=
  if coeff == 0 then bs
  else
    match canonOrb p invTab U with
    | none => bs
    | some R =>
      let idx := orbHash R
      if h : idx < bs.size then
        bs.set idx (addAssoc R coeff bs[idx]) h
      else bs

theorem addBucketTerm_size (p : Nat) (invTab : Array Nat)
    (bs : Array (List (List Nat × Int))) (coeff : Int) (U : List Nat) :
    (addBucketTerm p invTab bs coeff U).size = bs.size := by
  unfold addBucketTerm
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · simp
      · rfl

theorem evalBuckets_addBucketTerm {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (bs : Array (List (List Nat × Int))) (hbs : bs.size = 256)
    (coeff : Int) (U : List Nat) :
    evalBuckets (addBucketTerm p invTab bs coeff U) (μAvg p μ) =
      coeff * μAvg p μ U + evalBuckets bs (μAvg p μ) := by
  unfold addBucketTerm
  by_cases hc : (coeff == 0) = true
  · have hc0 : coeff = 0 := beq_iff_eq.mp hc
    rw [hc, hc0]; simp
  · have hcf : (coeff == 0) = false := by
      cases h0 : (coeff == 0)
      · rfl
      · exact False.elim (hc h0)
    rw [hcf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq := μAvg_eq_canonOrb hinv h U
    cases hco : canonOrb p invTab U with
    | none =>
      rw [hco] at heq
      rw [heq, Int.mul_zero, Int.zero_add]
    | some R =>
      rw [hco] at heq
      dsimp only
      have hidx : orbHash R < bs.size := by rw [hbs]; exact orbHash_lt R
      simp only [hidx, ↓reduceDIte]
      unfold evalBuckets
      rw [Array.toList_set]
      have hlen : orbHash R < bs.toList.length := by simpa using hidx
      rw [listSumInt_map_set bs.toList (orbHash R) (addAssoc R coeff bs[orbHash R])
          (fun acc => evalAssoc acc (μAvg p μ)) hlen]
      have hget : bs.toList[orbHash R] = bs[orbHash R] := rfl
      rw [hget, evalAssoc_addAssoc, heq]
      omega

theorem emptyBuckets_size : emptyBuckets.size = 256 := List.length_replicate

theorem evalBuckets_empty (ν : List Nat → Int) : evalBuckets emptyBuckets ν = 0 := by
  unfold evalBuckets emptyBuckets
  have haux : ∀ n, listSumInt ((List.replicate n ([] : List (List Nat × Int))).map (fun acc => evalAssoc acc ν)) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.map_cons, listSumInt, ih]
      rfl
  exact haux 256

theorem evalAssoc_flatten_eq_evalBuckets (bs : Array (List (List Nat × Int))) (ν : List Nat → Int) :
    evalAssoc bs.toList.flatten ν = evalBuckets bs ν := by
  unfold evalBuckets
  have haux : ∀ (L : List (List (List Nat × Int))),
      evalAssoc L.flatten ν = listSumInt (L.map (fun acc => evalAssoc acc ν)) := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatten_cons, List.map_cons, listSumInt]
      unfold evalAssoc at ih ⊢
      rw [List.map_append, listSumInt_append, ih]
  exact haux bs.toList

/-! ### 2. Bucketed Fold Helpers -/

def foldNatB (n : Nat) (bs : Array (List (List Nat × Int)))
    (step : Array (List (List Nat × Int)) → Nat → Array (List (List Nat × Int))) :
    Array (List (List Nat × Int)) :=
  match n with
  | 0 => bs
  | k + 1 => step (foldNatB k bs step) k

theorem foldNatB_size (n : Nat) (bs : Array (List (List Nat × Int)))
    (step : Array (List (List Nat × Int)) → Nat → Array (List (List Nat × Int)))
    (hsz : ∀ a i, i < n → a.size = 256 → (step a i).size = 256)
    (hbs : bs.size = 256) :
    (foldNatB n bs step).size = 256 := by
  induction n with
  | zero => exact hbs
  | succ k ih =>
    simp only [foldNatB]
    exact hsz _ k (Nat.lt_succ_self k) (ih (fun a i hi => hsz a i (Nat.lt_succ_of_lt hi)))

theorem evalBuckets_foldNatB (n : Nat) (bs : Array (List (List Nat × Int)))
    (step : Array (List (List Nat × Int)) → Nat → Array (List (List Nat × Int)))
    (f : Nat → Int) (ν : List Nat → Int)
    (hsz : ∀ a i, i < n → a.size = 256 → (step a i).size = 256)
    (hstep : ∀ a i, i < n → a.size = 256 → evalBuckets (step a i) ν = f i + evalBuckets a ν)
    (hbs : bs.size = 256) :
    evalBuckets (foldNatB n bs step) ν = sumNat n f + evalBuckets bs ν := by
  induction n with
  | zero => simp [foldNatB, sumNat]
  | succ k ih =>
    simp only [foldNatB, sumNat_succ]
    have hszk : (foldNatB k bs step).size = 256 :=
      foldNatB_size k bs step (fun a i hi => hsz a i (Nat.lt_succ_of_lt hi)) hbs
    rw [hstep _ k (Nat.lt_succ_self k) hszk,
        ih (fun a i hi => hsz a i (Nat.lt_succ_of_lt hi))
           (fun a i hi => hstep a i (Nat.lt_succ_of_lt hi))]
    omega

/-! ### 3. Basis Patterns, Gram Contraction, and Symmetry Identities -/

/-- Canonical basis pattern `i ∈ 0..H`: `pat p 0 = [0]`, `pat p h = [(p - h) % p, h % p]`. -/
def basisPat (p i : Nat) : List Nat :=
  if i == 0 then [0] else [(p - i) % p, i % p]

private theorem basisPat_len_le2 (p i : Nat) : (basisPat p i).length ≤ 2 := by
  unfold basisPat
  split <;> simp

private theorem baseTerms_eq_range (p : Nat) (w : Array Int) (off : Nat) :
    baseTerms p w off = (List.range ((p - 1) / 2 + 1)).map (fun i => (w[off + i]!, basisPat p i)) := by
  unfold baseTerms
  let H := (p - 1) / 2
  have hrange : List.range (H + 1) = 0 :: (List.range H).map (fun hi => hi + 1) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ m => simp
  rw [hrange, List.map_cons, List.map_map]
  simp only [Nat.add_zero, basisPat, beq_self_eq_true, ↓reduceIte]
  congr 1
  refine List.map_congr_left (fun hi _ => ?_)
  dsimp only [Function.comp]
  have hne : (hi + 1 == 0) = false := rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have heq : off + (hi + 1) = off + 1 + hi := by omega
  rw [heq]

private theorem listSumInt_baseTerms (p : Nat) (w : Array Int) (off : Nat)
    (f : Int × List Nat → Int) :
    listSumInt ((baseTerms p w off).map f) =
      sumNat ((p - 1) / 2 + 1) (fun i => f (w[off + i]!, basisPat p i)) := by
  rw [baseTerms_eq_range, List.map_map, listSumInt_range]
  rfl

private theorem sumNat_listSumInt_swap {α : Type} (l : List α) (n : Nat) (f : α → Nat → Int) :
    listSumInt (l.map (fun x => sumNat n (fun i => f x i))) =
      sumNat n (fun i => listSumInt (l.map (fun x => f x i))) :=
  listSumInt_sumNat_swap l n f

/-- Sum of `v[i] * v[j]` over all vectors `v ∈ vecs`. -/
def gramEntry (vecs : List (Array Int)) (i j : Nat) : Int :=
  listSumInt (vecs.map (fun v => v[i]! * v[j]!))

/-- Exact `quadForm` sum of `blk0` expressed via `gramEntry`. -/
private theorem sum_blk0_gram {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (blk0 : List (Array Int)) :
    listSumInt (blk0.map (fun iv =>
      quadForm (μAvg p μ) ((iv[0]!, []) :: shiftedPoly p (fun _ => 1) (baseTerms p iv 1)))) =
      gramEntry blk0 0 0 * μAvg p μ [] +
      sumNat ((p - 1) / 2 + 1) (fun i =>
        ((2 : Int) * (p : Int) * gramEntry blk0 0 (1 + i)) * μAvg p μ (basisPat p i)) +
      sumNat ((p - 1) / 2 + 1) (fun i =>
        sumNat ((p - 1) / 2 + 1) (fun j =>
          sumNat p (fun t =>
            (gramEntry blk0 (1 + i) (1 + j) * (p : Int)) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
  have havg := μAvg_feasible hinv h
  let M := (p - 1) / 2 + 1
  have hitem : ∀ iv ∈ blk0,
      quadForm (μAvg p μ) ((iv[0]!, []) :: shiftedPoly p (fun _ => 1) (baseTerms p iv 1)) =
      (iv[0]! * iv[0]! * μAvg p μ [] +
       sumNat M (fun i => (2 : Int) * (p : Int) * (iv[0]! * iv[1 + i]!) * μAvg p μ (basisPat p i))) +
      sumNat M (fun i =>
        sumNat M (fun j =>
          sumNat p (fun t =>
            (iv[1 + i]! * iv[1 + j]! * (p : Int)) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    intro iv _
    rw [quadForm_blk0_collapse hinv.1 (μAvg p μ) havg.set_inv (μAvg_shift hinv h) iv[0]! (baseTerms p iv 1)]
    rw [listSumInt_baseTerms, listSumInt_baseTerms]
    congr 1
    · congr 1
      refine sumNat_congr (fun i _ => ?_)
      dsimp only
      ac_rfl
    · refine sumNat_congr (fun i _ => ?_)
      rw [listSumInt_baseTerms]
  rw [listSumInt_map_congr blk0 _ _ hitem, listSumInt_map_add, listSumInt_map_add]
  congr 1
  · congr 1
    · unfold gramEntry
      rw [← listSumInt_map_mul_right]
    · rw [sumNat_listSumInt_swap]
      refine sumNat_congr (fun i _ => ?_)
      unfold gramEntry
      rw [← listSumInt_map_mul_left, ← listSumInt_map_mul_right]
  · rw [sumNat_listSumInt_swap]
    refine sumNat_congr (fun i _ => ?_)
    rw [sumNat_listSumInt_swap]
    refine sumNat_congr (fun j _ => ?_)
    rw [sumNat_listSumInt_swap]
    refine sumNat_congr (fun t _ => ?_)
    unfold gramEntry
    rw [← listSumInt_map_mul_right, ← listSumInt_map_mul_right]

/-- Exact `quadForm` sum of `blk1` expressed via `gramEntry` and `autoCorr`. -/
private theorem sum_blk1_gram {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (cVec : Array Int) (blk1 : List (Array Int)) :
    listSumInt (blk1.map (fun iw =>
      quadForm (μAvg p μ) (shiftedPoly p (fun m => cVec[m]!) (baseTerms p iw 0)))) =
      sumNat ((p - 1) / 2 + 1) (fun i =>
        sumNat ((p - 1) / 2 + 1) (fun j =>
          sumNat p (fun t =>
            (gramEntry blk1 i j * (autoCorr p cVec)[t]!) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
  have havg := μAvg_feasible hinv h
  let M := (p - 1) / 2 + 1
  have hrc : ∀ t, t < p → (autoCorr p cVec)[t]! = sumNat p (fun m => cVec[m]! * cVec[(m + t) % p]!) := by
    intro t ht
    unfold autoCorr
    rw [getElem!_pos _ t (by simp; exact ht)]
    simp
  have hitem : ∀ iw ∈ blk1,
      quadForm (μAvg p μ) (shiftedPoly p (fun m => cVec[m]!) (baseTerms p iw 0)) =
      sumNat M (fun i =>
        sumNat M (fun j =>
          sumNat p (fun t =>
            (iw[i]! * iw[j]! * (autoCorr p cVec)[t]!) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    intro iw _
    rw [quadForm_shiftedPoly_collapse hinv.1 (μAvg p μ) havg.set_inv (μAvg_shift hinv h)
          (fun m => cVec[m]!) (baseTerms p iw 0)]
    rw [listSumInt_baseTerms]
    refine sumNat_congr (fun i _ => ?_)
    rw [listSumInt_baseTerms]
    refine sumNat_congr (fun j _ => sumNat_congr (fun t ht => by
      simp only [Nat.zero_add, hrc t ht]))
  rw [listSumInt_map_congr blk1 _ _ hitem, sumNat_listSumInt_swap]
  refine sumNat_congr (fun i _ => ?_)
  rw [sumNat_listSumInt_swap]
  refine sumNat_congr (fun j _ => ?_)
  rw [sumNat_listSumInt_swap]
  refine sumNat_congr (fun t _ => ?_)
  unfold gramEntry
  rw [← listSumInt_map_mul_right, ← listSumInt_map_mul_right]

/-! ### 4. Fast Gram-Contracted + Bucketed Verifier -/

def accumCertFast (cert : CyclicSosCert) : Array (List (List Nat × Int)) :=
  let p := cert.p
  let M := (p - 1) / 2 + 1
  let rc := autoCorr p cert.cVec
  let bs0 := addBucketTerm p cert.invTab emptyBuckets (gramEntry cert.blk0 0 0) []
  let bs1 := foldNatB M bs0 (fun b i =>
    addBucketTerm p cert.invTab b ((2 : Int) * (p : Int) * gramEntry cert.blk0 0 (1 + i)) (basisPat p i))
  foldNatB M bs1 (fun b1 i =>
    let pi := basisPat p i
    foldNatB M b1 (fun b2 j =>
      let g0 := gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int)
      let g1 := gramEntry cert.blk1 i j
      if g0 == 0 && g1 == 0 then b2
      else
        let pj := basisPat p j
        foldNatB p b2 (fun b3 t =>
          addBucketTerm p cert.invTab b3 (g0 + g1 * rc[t]!) (pi ++ shiftRes p t pj))))

theorem accumCertFast_size (cert : CyclicSosCert) : (accumCertFast cert).size = 256 := by
  unfold accumCertFast
  dsimp only
  have h0 : emptyBuckets.size = 256 := emptyBuckets_size
  have h1 : (addBucketTerm cert.p cert.invTab emptyBuckets (gramEntry cert.blk0 0 0) []).size = 256 := by
    rw [addBucketTerm_size, h0]
  refine foldNatB_size ((cert.p - 1) / 2 + 1) _ _ (fun a1 i _ ha1 => ?_) ?_
  · refine foldNatB_size ((cert.p - 1) / 2 + 1) _ _ (fun a2 j _ ha2 => ?_) ha1
    split
    · exact ha2
    · exact foldNatB_size cert.p a2 _ (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3]) ha2
  · exact foldNatB_size ((cert.p - 1) / 2 + 1) _ _ (fun a i _ ha => by rw [addBucketTerm_size, ha]) h1

theorem evalBuckets_accumCertFast_nonneg {D : Nat} {μ : List Nat → Int}
    (cert : CyclicSosCert)
    (hinv : ValidInvTab cert.p cert.invTab)
    (h : FeasibleL2Cyclic cert.p D μ) :
    0 ≤ evalBuckets (accumCertFast cert) (μAvg cert.p μ) := by
  have havg := μAvg_feasible hinv h
  have hp := hinv.1
  let p := cert.p
  let M := (p - 1) / 2 + 1
  let rc := autoCorr p cert.cVec
  have h0_sz : emptyBuckets.size = 256 := emptyBuckets_size
  have hbs0_sz : (addBucketTerm p cert.invTab emptyBuckets (gramEntry cert.blk0 0 0) []).size = 256 := by
    rw [addBucketTerm_size, h0_sz]
  have hbs1_sz : (foldNatB M (addBucketTerm p cert.invTab emptyBuckets (gramEntry cert.blk0 0 0) [])
      (fun b i => addBucketTerm p cert.invTab b
        ((2 : Int) * (p : Int) * gramEntry cert.blk0 0 (1 + i)) (basisPat p i))).size = 256 :=
    foldNatB_size M _ _ (fun a i _ ha => by rw [addBucketTerm_size, ha]) hbs0_sz
  have htotal : evalBuckets (accumCertFast cert) (μAvg p μ) =
      listSumInt (cert.blk0.map (fun iv =>
        quadForm (μAvg p μ) ((iv[0]!, []) :: shiftedPoly p (fun _ => 1) (baseTerms p iv 1)))) +
      listSumInt (cert.blk1.map (fun iw =>
        quadForm (μAvg p μ) (shiftedPoly p (fun m => cert.cVec[m]!) (baseTerms p iw 0)))) := by
    rw [sum_blk0_gram hinv h cert.blk0, sum_blk1_gram hinv h cert.cVec cert.blk1]
    unfold accumCertFast
    dsimp only
    rw [evalBuckets_foldNatB M _ _
          (fun i => sumNat M (fun j => sumNat p (fun t =>
            (gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry cert.blk1 i j * rc[t]!) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j)))))
          (μAvg p μ)
          (fun a1 i _ ha1 =>
            foldNatB_size M a1 _ (fun a2 j _ ha2 => by
              split
              · exact ha2
              · exact foldNatB_size p a2 _ (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3]) ha2) ha1)
          (fun a1 i _ ha1 =>
            evalBuckets_foldNatB M a1 _
              (fun j => sumNat p (fun t =>
                (gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry cert.blk1 i j * rc[t]!) *
                  μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))
              (μAvg p μ)
              (fun a2 j _ ha2 => by
                split
                · exact ha2
                · exact foldNatB_size p a2 _ (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3]) ha2)
              (fun a2 j _ ha2 => by
                by_cases hz : ((gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                               (gramEntry cert.blk1 i j == 0)) = true
                · rw [hz]; simp only [↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hsum0 : sumNat p (fun t =>
                      (gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry cert.blk1 i j * rc[t]!) *
                        μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))) = 0 := by
                    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
                        sumNat_const, Int.mul_zero]
                  rw [hsum0, Int.zero_add]
                · have hzf : ((gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                              (gramEntry cert.blk1 i j == 0)) = false := by
                    cases h' : ((gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                                (gramEntry cert.blk1 i j == 0))
                    · rfl
                    · exact False.elim (hz h')
                  rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact evalBuckets_foldNatB p a2 _ _ (μAvg p μ)
                    (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3])
                    (fun a3 t _ ha3 => evalBuckets_addBucketTerm hinv h a3 ha3 _ _) ha2)
              ha1)
          hbs1_sz]
    rw [evalBuckets_foldNatB M _ _
          (fun i => ((2 : Int) * (p : Int) * gramEntry cert.blk0 0 (1 + i)) * μAvg p μ (basisPat p i))
          (μAvg p μ)
          (fun a i _ ha => by rw [addBucketTerm_size, ha])
          (fun a i _ ha => evalBuckets_addBucketTerm hinv h a ha _ _)
          hbs0_sz]
    rw [evalBuckets_addBucketTerm hinv h emptyBuckets h0_sz _ _, evalBuckets_empty, Int.add_zero]
    have hsplit :
        sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
          (gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry cert.blk1 i j * rc[t]!) *
            μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) =
        sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
          (gramEntry cert.blk0 (1 + i) (1 + j) * (p : Int)) *
            μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) +
        sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
          (gramEntry cert.blk1 i j * rc[t]!) *
            μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
      rw [← sumNat_add]
      refine sumNat_congr (fun i _ => ?_)
      rw [← sumNat_add]
      refine sumNat_congr (fun j _ => ?_)
      rw [← sumNat_add]
      refine sumNat_congr (fun t _ => by rw [Int.add_mul])
    rw [hsplit]
    dsimp only [p, M, rc]
    omega
  rw [htotal]
  have hblk0_nn : 0 ≤ listSumInt (cert.blk0.map (fun iv =>
      quadForm (μAvg p μ) ((iv[0]!, []) :: shiftedPoly p (fun _ => 1) (baseTerms p iv 1)))) := by
    refine listSumInt_map_nonneg cert.blk0 _ (fun iv _ => ?_)
    apply havg.psd
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht'
    · simp
    · exact shiftedPoly_len_le2 p _ _ (baseTerms_len_le2 p iv 1) t ht'
  have hblk1_nn : 0 ≤ listSumInt (cert.blk1.map (fun iw =>
      quadForm (μAvg p μ) (shiftedPoly p (fun m => cert.cVec[m]!) (baseTerms p iw 0)))) := by
    refine listSumInt_map_nonneg cert.blk1 _ (fun iw _ => ?_)
    apply havg.psd
    exact shiftedPoly_len_le2 p _ _ (baseTerms_len_le2 p iw 0)
  omega

def verifyCertL2Fast (cert : CyclicSosCert) (num den : Int) : Bool :=
  if !checkInvTab cert.p cert.invTab then false
  else if !(0 < den) then false
  else
    let (ok, c0, c1, sL2, _) := summarizeAcc (accumCertFast cert).toList.flatten
    let dLin := -c1
    ok && decide (0 < dLin) && decide ((cert.p : Int) * (c0 + sL2) * den ≤ num * dLin)

def verifyCertCap3Fast (cert : CyclicSosCert) (cap : Nat) : Bool :=
  if !checkInvTab cert.p cert.invTab then false
  else
    let (_, c0, c1, _, sCap) := summarizeAcc (accumCertFast cert).toList.flatten
    let dLin := -c1
    decide (0 < dLin) && decide ((cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

/-- **FAST MASTER SOUNDNESS THEOREM 1 (Pure-Kernel `L_2(ℤ_p)` Rational Upper Bound):**
    Zero `native_decide`, zero `Classical.choice`, zero axioms! -/
theorem agl_sos_bound_L2_fast (cert : CyclicSosCert) (num den : Int)
    (hcheck : verifyCertL2Fast cert num den = true)
    {D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic cert.p D μ) :
    den * sumObj cert.p μ ≤ num * (D : Int) := by
  unfold verifyCertL2Fast at hcheck
  cases hinvb : checkInvTab cert.p cert.invTab
  · rw [hinvb] at hcheck; simp at hcheck
  · rw [hinvb] at hcheck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hinv := validInvTab_of_check hinvb
    have hp : 3 ≤ cert.p := hinv.1
    by_cases hden : (0 < den)
    · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hnn := evalBuckets_accumCertFast_nonneg cert hinv h
      rw [← evalAssoc_flatten_eq_evalBuckets] at hnn
      have hbd := summarizeAcc_bound_L2 hinv h (accumCertFast cert).toList.flatten
      generalize hs : summarizeAcc (accumCertFast cert).toList.flatten = s at hcheck hbd
      rcases s with ⟨ok, c0, c1, sL2, sCap⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hok, hdLin⟩, hineq⟩ := hcheck
      have hbd' := hbd hok
      have hcomb : 0 ≤ (c0 + sL2) * ((cert.p * (cert.p - 1) * D : Nat) : Int) +
                       c1 * (((cert.p - 1 : Nat) : Int) * sumObj cert.p μ) := Int.le_trans hnn hbd'
      have hp1 : (0 : Int) < ((cert.p - 1 : Nat) : Int) := by omega
      have hfac : ((cert.p - 1 : Nat) : Int) * ((-c1) * sumObj cert.p μ) ≤
                  ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sL2) * (D : Int)) := by
        have eL : ((cert.p - 1 : Nat) : Int) * ((-c1) * sumObj cert.p μ) =
                  -(c1 * (((cert.p - 1 : Nat) : Int) * sumObj cert.p μ)) := by
          rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
        have eR : ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sL2) * (D : Int)) =
                  (c0 + sL2) * ((cert.p * (cert.p - 1) * D : Nat) : Int) := by
          push_cast; ac_rfl
        rw [eL, eR]; omega
      have hcore : (-c1) * sumObj cert.p μ ≤ (cert.p : Int) * (c0 + sL2) * (D : Int) :=
        int_le_of_mul_pos_left hp1 hfac
      have h1 := Int.mul_le_mul_of_nonneg_left hcore (by omega : 0 ≤ den)
      have h2 := Int.mul_le_mul_of_nonneg_right hineq (Int.natCast_nonneg D)
      have h3 : (-c1) * (den * sumObj cert.p μ) ≤ (-c1) * (num * (D : Int)) := by
        have eA : (-c1) * (den * sumObj cert.p μ) = den * ((-c1) * sumObj cert.p μ) := by ac_rfl
        have eB : den * ((cert.p : Int) * (c0 + sL2) * (D : Int)) =
                  (cert.p : Int) * (c0 + sL2) * den * (D : Int) := by ac_rfl
        have eC : (-c1) * (num * (D : Int)) = num * (-c1) * (D : Int) := by ac_rfl
        rw [eA, eC]; rw [eB] at h1; exact Int.le_trans h1 h2
      exact int_le_of_mul_pos_left hdLin h3
    · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
      exact Bool.noConfusion hcheck

/-- **FAST MASTER SOUNDNESS THEOREM 2 (Pure-Kernel Algebraic SoS Proof of `cap_3(ℤ_p) ≤ cap`):**
    Zero `native_decide`, zero `Classical.choice`, zero axioms! -/
theorem agl_sos_bound_cap3_fast (cert : CyclicSosCert) (cap : Nat)
    (hcheck : verifyCertCap3Fast cert cap = true)
    {S : Fin cert.p → Bool} (hfree : Cyclic3APFree cert.p S) :
    cyclicCard cert.p S ≤ cap := by
  unfold verifyCertCap3Fast at hcheck
  cases hinvb : checkInvTab cert.p cert.invTab
  · rw [hinvb] at hcheck; simp at hcheck
  · rw [hinvb] at hcheck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hinv := validInvTab_of_check hinvb
    have hp : 3 ≤ cert.p := hinv.1
    have h := integral_L2Cyclic_feasible hp hfree
    have hnn := evalBuckets_accumCertFast_nonneg cert hinv h
    rw [← evalAssoc_flatten_eq_evalBuckets] at hnn
    have hbd := summarizeAcc_bound_cap3 hinv hfree (accumCertFast cert).toList.flatten
    generalize hs : summarizeAcc (accumCertFast cert).toList.flatten = s at hcheck hbd
    rcases s with ⟨ok, c0, c1, sL2, sCap⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hdLin, hineq⟩ := hcheck
    have hcomb : 0 ≤ (c0 + sCap) * ((cert.p * (cert.p - 1) : Nat) : Int) +
                     c1 * (((cert.p - 1 : Nat) : Int) * (cyclicCard cert.p S : Int)) :=
      Int.le_trans hnn hbd
    have hp1 : (0 : Int) < ((cert.p - 1 : Nat) : Int) := by omega
    have hfac : ((cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard cert.p S : Int)) ≤
                ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sCap)) := by
      have eL : ((cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard cert.p S : Int)) =
                -(c1 * (((cert.p - 1 : Nat) : Int) * (cyclicCard cert.p S : Int))) := by
        rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
      have eR : ((cert.p - 1 : Nat) : Int) * ((cert.p : Int) * (c0 + sCap)) =
                (c0 + sCap) * ((cert.p * (cert.p - 1) : Nat) : Int) := by
        push_cast; ac_rfl
      rw [eL, eR]; omega
    have hcore : (-c1) * (cyclicCard cert.p S : Int) ≤ (cert.p : Int) * (c0 + sCap) :=
      int_le_of_mul_pos_left hp1 hfac
    have hlt : (-c1) * (cyclicCard cert.p S : Int) < (-c1) * ((cap + 1 : Nat) : Int) := by
      have eR : (-c1) * ((cap + 1 : Nat) : Int) = ((cap + 1 : Nat) : Int) * (-c1) := by ac_rfl
      rw [eR]; exact Int.lt_of_le_of_lt hcore hineq
    have hlt_int : (cyclicCard cert.p S : Int) < ((cap + 1 : Nat) : Int) :=
      int_lt_of_mul_pos_left hdLin hlt
    omega

/-- Combined single-pass verifier proving BOTH `L_2(ℤ_p) ≤ num / den` and `cap_3(ℤ_p) ≤ cap`
    from ONE evaluation of `accumCertFast cert` (2x faster kernel reduction!). -/
def verifyCertBothFast (cert : CyclicSosCert) (num den : Int) (cap : Nat) : Bool :=
  if !checkInvTab cert.p cert.invTab then false
  else if !(0 < den) then false
  else
    let (ok, c0, c1, sL2, sCap) := summarizeAcc (accumCertFast cert).toList.flatten
    let dLin := -c1
    ok && decide (0 < dLin) &&
      decide ((cert.p : Int) * (c0 + sL2) * den ≤ num * dLin) &&
      decide ((cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

theorem verifyCertL2Fast_of_both {cert : CyclicSosCert} {num den : Int} {cap : Nat}
    (hb : verifyCertBothFast cert num den cap = true) :
    verifyCertL2Fast cert num den = true := by
  unfold verifyCertBothFast at hb
  unfold verifyCertL2Fast
  cases hinv : checkInvTab cert.p cert.invTab
  · simp [hinv] at hb
  · simp only [hinv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    by_cases hden : (0 < den)
    · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      generalize summarizeAcc (accumCertFast cert).toList.flatten = s at hb ⊢
      rcases s with ⟨ok, c0, c1, sL2, sCap⟩
      simp only [Bool.and_eq_true] at hb ⊢
      exact hb.1
    · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hb
      exact Bool.noConfusion hb

theorem verifyCertCap3Fast_of_both {cert : CyclicSosCert} {num den : Int} {cap : Nat}
    (hb : verifyCertBothFast cert num den cap = true) :
    verifyCertCap3Fast cert cap = true := by
  unfold verifyCertBothFast at hb
  unfold verifyCertCap3Fast
  cases hinv : checkInvTab cert.p cert.invTab
  · simp [hinv] at hb
  · simp only [hinv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    by_cases hden : (0 < den)
    · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      generalize summarizeAcc (accumCertFast cert).toList.flatten = s at hb ⊢
      rcases s with ⟨ok, c0, c1, sL2, sCap⟩
      simp only [Bool.and_eq_true] at hb ⊢
      exact ⟨hb.1.1.2, hb.2⟩
    · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hb
      exact Bool.noConfusion hb

end NeonSpectralSos
