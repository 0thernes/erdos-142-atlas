import NeonSpectralSos.Lasserre2CyclicWitness

/-!
# Zero-`Array.getElem!` Streaming-List + Depth-3 `QTree` Pure-Kernel Verifier

Eliminates the `O(N^2)` kernel `whnf` penalty of random-access `Array.getElem!` inside
`accumCertWit` by streaming `rc`, `lin0`, `g0`, `g1`, and witness codes strictly via
`head :: tail` `List` recursion (`O(1)` per step in `whnf`!) and indexing `orbReps`
via a depth-3 `QTree (List Nat)` (`O(3)` per lookup!).

Zero `native_decide`, zero `Classical.choice`, zero axioms (`[]`)!
-/

namespace NeonSpectralSos

/-! ### 1. Depth-3 `QTree (List Nat)` for O(3) Orbit-Representative Lookup -/

def QTree.getOrb (idx : Nat) : QTree (List Nat) → List Nat
  | .leaf r => r
  | .node a b c d =>
    match idx % 4 with
    | 0 => QTree.getOrb (idx / 4) a
    | 1 => QTree.getOrb (idx / 4) b
    | 2 => QTree.getOrb (idx / 4) c
    | _ => QTree.getOrb (idx / 4) d

def evalAssocOrb (acc : List (Nat × Int)) (orbTree : QTree (List Nat)) (ν : List Nat → Int) : Int :=
  listSumInt (acc.map (fun kv => kv.2 * ν (orbTree.getOrb kv.1)))

theorem evalAssocOrb_addAssocNat (k : Nat) (v : Int) (acc : List (Nat × Int))
    (orbTree : QTree (List Nat)) (ν : List Nat → Int) :
    evalAssocOrb (addAssocNat k v acc) orbTree ν =
      v * ν (orbTree.getOrb k) + evalAssocOrb acc orbTree ν := by
  induction acc with
  | nil =>
    unfold addAssocNat evalAssocOrb
    by_cases hv : (v == 0) = true
    · have hv0 : v = 0 := beq_iff_eq.mp hv
      rw [hv, hv0]; simp [listSumInt]
    · have hvf : (v == 0) = false := by
        cases h0 : (v == 0)
        · rfl
        · exact False.elim (hv h0)
      rw [hvf]; simp [listSumInt]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    unfold addAssocNat
    by_cases hk : (k == k') = true
    · have hkeq : k = k' := beq_iff_eq.mp hk
      subst hkeq
      rw [hk]
      simp only [↓reduceIte, evalAssocOrb, List.map_cons, listSumInt, Int.add_mul]
      omega
    · have hkf : (k == k') = false := by
        cases h0 : (k == k')
        · rfl
        · exact False.elim (hk h0)
      rw [hkf]
      simp only [Bool.false_eq_true, ↓reduceIte, evalAssocOrb, List.map_cons, listSumInt]
      unfold evalAssocOrb at ih
      rw [ih]; omega

def QTreeNat.evalOrb (t : QTree (List (Nat × Int))) (orbTree : QTree (List Nat)) (ν : List Nat → Int) : Int :=
  match t with
  | .leaf acc => evalAssocOrb acc orbTree ν
  | .node a b c d =>
    QTreeNat.evalOrb a orbTree ν + QTreeNat.evalOrb b orbTree ν +
    QTreeNat.evalOrb c orbTree ν + QTreeNat.evalOrb d orbTree ν

theorem QTreeNat.evalOrb_empty (orbTree : QTree (List Nat)) (ν : List Nat → Int) :
    QTreeNat.evalOrb QTreeNat.empty orbTree ν = 0 := rfl

theorem QTreeNat.evalAssocOrb_toList (t : QTree (List (Nat × Int)))
    (orbTree : QTree (List Nat)) (ν : List Nat → Int) :
    evalAssocOrb (QTreeNat.toList t) orbTree ν = QTreeNat.evalOrb t orbTree ν := by
  induction t with
  | leaf acc => rfl
  | node a b c d iha ihb ihc ihd =>
    simp only [QTreeNat.toList, QTreeNat.evalOrb]
    unfold evalAssocOrb at iha ihb ihc ihd ⊢
    simp only [List.map_append, listSumInt_append]
    rw [iha, ihb, ihc, ihd]

theorem QTreeNat.evalOrb_addAt (idx k : Nat) (v : Int) (t : QTree (List (Nat × Int)))
    (orbTree : QTree (List Nat)) (ν : List Nat → Int) :
    QTreeNat.evalOrb (QTreeNat.addAt idx k v t) orbTree ν =
      v * ν (orbTree.getOrb k) + QTreeNat.evalOrb t orbTree ν := by
  induction t generalizing idx with
  | leaf acc =>
    simp only [QTreeNat.addAt, QTreeNat.evalOrb]
    exact evalAssocOrb_addAssocNat k v acc orbTree ν
  | node a b c d iha ihb ihc ihd =>
    simp only [QTreeNat.addAt]
    cases idx % 4 with
    | zero => simp only [QTreeNat.evalOrb, iha]; omega
    | succ m =>
      cases m with
      | zero => simp only [QTreeNat.evalOrb, ihb]; omega
      | succ m2 =>
        cases m2 with
        | zero => simp only [QTreeNat.evalOrb, ihc]; omega
        | succ _ => simp only [QTreeNat.evalOrb, ihd]; omega

def toRepAssocOrb (orbTree : QTree (List Nat)) (L : List (Nat × Int)) : List (List Nat × Int) :=
  L.map (fun kv => (orbTree.getOrb kv.1, kv.2))

theorem evalAssoc_toRepAssocOrb (orbTree : QTree (List Nat)) (L : List (Nat × Int)) (ν : List Nat → Int) :
    evalAssoc (toRepAssocOrb orbTree L) ν = evalAssocOrb L orbTree ν := by
  unfold evalAssoc evalAssocOrb toRepAssocOrb
  rw [List.map_map]
  rfl

/-! ### 2. O(1) Streaming Witness Step & List-Stream Accumulators -/

def addStreamTerm (p : Nat) (orbTree : QTree (List Nat))
    (st : Bool × QTree (List (Nat × Int)))
    (coeff : Int) (U : List Nat) (code : Nat) : Bool × QTree (List (Nat × Int)) :=
  if !st.1 then st
  else if coeff == 0 then st
  else
    let q := code / 2
    if code % 2 == 0 then
      let a := q / p
      let d := q % p
      if checkApWit p a d U then st else (false, st.2)
    else
      let s := q % p
      let q2 := q / p
      let a := q2 % p
      let id := q2 / p
      if decide (1 ≤ a) && decide (a < p) &&
         sameResBool p (affMap p a s U) (orbTree.getOrb id) then
        (true, QTreeNat.addAt id id coeff st.2)
      else (false, st.2)

theorem addStreamTerm_sound {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbTree : QTree (List Nat))
    (st : Bool × QTree (List (Nat × Int)))
    (coeff : Int) (U : List Nat) (code : Nat) :
    let st' := addStreamTerm p orbTree st coeff U code
    st'.1 = true →
    st.1 = true ∧ QTreeNat.evalOrb st'.2 orbTree (μAvg p μ) =
      coeff * μAvg p μ U + QTreeNat.evalOrb st.2 orbTree (μAvg p μ) := by
  have havg := μAvg_feasible hinv h
  unfold addStreamTerm
  cases hst : st.1
  · simp only [Bool.not_false, ↓reduceIte]
    intro hf; exact Bool.noConfusion (hst ▸ hf)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (coeff == 0) = true
    · have hc0 : coeff = 0 := beq_iff_eq.mp hc
      simp only [hc0, Int.zero_mul, Int.zero_add]
      intro _; exact ⟨trivial, rfl⟩
    · have hcf : (coeff == 0) = false := by
        cases h0 : (coeff == 0)
        · rfl
        · exact False.elim (hc h0)
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hev : (code % 2 == 0) = true
      · simp only [hev, ↓reduceIte]
        cases hap : checkApWit p (code / 2 / p) (code / 2 % p) U
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hf; exact False.elim hf
        · simp only [↓reduceIte]
          intro _
          refine ⟨trivial, ?_⟩
          have h0 : μAvg p μ U = 0 := havg.ap_zero U (hasCyclic3AP_of_wit hap)
          rw [h0, Int.mul_zero, Int.zero_add]
      · have hevf : (code % 2 == 0) = false := by
          cases h0 : (code % 2 == 0)
          · rfl
          · exact False.elim (hev h0)
        simp only [hevf, Bool.false_eq_true, ↓reduceIte]
        cases hchk : (decide (1 ≤ code / 2 / p % p) && decide (code / 2 / p % p < p) &&
                      sameResBool p (affMap p (code / 2 / p % p) (code / 2 % p) U) (orbTree.getOrb (code / 2 / p / p)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hf; exact False.elim hf
        · simp only [↓reduceIte]
          intro _
          refine ⟨trivial, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨⟨ha1, hap⟩, hsameb⟩ := hchk
          have heq : μAvg p μ U = μAvg p μ (orbTree.getOrb (code / 2 / p / p)) := by
            rw [← μAvg_aff_invariant hinv h (code / 2 / p % p) (code / 2 % p) ha1 hap U]
            exact havg.set_inv _ _ (sameRes_of_bool hsameb)
          rw [QTreeNat.evalOrb_addAt, heq]

/-- Stream `t = 0, 1, ..., len-1` over zipped `(rc_t, code_t)` lists — ZERO `Array.getElem!`! -/
def streamT (p : Nat) (orbTree : QTree (List Nat)) (pi pj : List Nat) (gv0 gv1 : Int) :
    Nat → List Int → List Nat → (Bool × QTree (List (Nat × Int))) → (Bool × QTree (List (Nat × Int)))
  | _, [], [], st => st
  | t, r :: rs, c :: cs, st =>
    let st' := addStreamTerm p orbTree st (gv0 + gv1 * r) (pi ++ shiftRes p t pj) c
    streamT p orbTree pi pj gv0 gv1 (t + 1) rs cs st'
  | _, _, _, st => (false, st.2)

private theorem listSumInt_range_succ_zero (n : Nat) (f : Nat → Int) :
    listSumInt ((List.range (n + 1)).map f) =
      f 0 + listSumInt ((List.range n).map (fun i => f (i + 1))) := by
  have hr : List.range (n + 1) = 0 :: (List.range n).map (fun i => i + 1) := by
    apply List.ext_getElem
    · simp
    · intro i _ _; cases i <;> simp
  rw [hr, List.map_cons, List.map_map, listSumInt]
  rfl

theorem streamT_sound {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbTree : QTree (List Nat)) (pi pj : List Nat) (gv0 gv1 : Int) :
    ∀ (t0 : Nat) (rs : List Int) (cs : List Nat) (st : Bool × QTree (List (Nat × Int))),
      (streamT p orbTree pi pj gv0 gv1 t0 rs cs st).1 = true →
      rs.length = cs.length ∧
      st.1 = true ∧
      QTreeNat.evalOrb (streamT p orbTree pi pj gv0 gv1 t0 rs cs st).2 orbTree (μAvg p μ) =
        listSumInt ((List.range rs.length).map (fun dt =>
          (gv0 + gv1 * rs[dt]!) * μAvg p μ (pi ++ shiftRes p (t0 + dt) pj))) +
        QTreeNat.evalOrb st.2 orbTree (μAvg p μ) := by
  intro t0 rs
  induction rs generalizing t0 with
  | nil =>
    intro cs st hok
    cases cs with
    | nil =>
      simp only [streamT] at hok ⊢
      exact ⟨rfl, hok, by simp [listSumInt]⟩
    | cons _ _ =>
      simp only [streamT] at hok; exact Bool.noConfusion hok
  | cons r rs ih =>
    intro cs st hok
    cases cs with
    | nil =>
      simp only [streamT] at hok; exact Bool.noConfusion hok
    | cons c cs =>
      simp only [streamT] at hok ⊢
      have ⟨hlen, hst1, heq1⟩ := ih (t0 + 1) cs _ hok
      have ⟨hst0, heq0⟩ := addStreamTerm_sound hinv h orbTree st (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) c hst1
      refine ⟨by simp [hlen], hst0, ?_⟩
      rw [heq1, heq0]
      simp only [List.length_cons]
      rw [listSumInt_range_succ_zero rs.length (fun dt =>
            (gv0 + gv1 * (r :: rs)[dt]!) * μAvg p μ (pi ++ shiftRes p (t0 + dt) pj))]
      simp only [Nat.add_zero, getElem!_pos (r :: rs) 0 (by simp), List.getElem_cons_zero]
      have htail :
          listSumInt ((List.range rs.length).map (fun dt =>
            (gv0 + gv1 * rs[dt]!) * μAvg p μ (pi ++ shiftRes p (t0 + 1 + dt) pj))) =
          listSumInt ((List.range rs.length).map (fun dt =>
            (gv0 + gv1 * (r :: rs)[dt + 1]!) * μAvg p μ (pi ++ shiftRes p (t0 + (dt + 1)) pj))) := by
        refine listSumInt_map_congr (List.range rs.length) _ _ (fun dt hdt => ?_)
        have hlt : dt < rs.length := List.mem_range.mp hdt
        have h1 : (r :: rs)[dt + 1]! = rs[dt]! := by
          rw [getElem!_pos (r :: rs) (dt + 1) (by simp; omega), getElem!_pos rs dt hlt]; rfl
        have h2 : t0 + 1 + dt = t0 + (dt + 1) := by omega
        rw [h1, h2]
      rw [htail]
      omega

/-- Stream `j = 0..M-1` for fixed `i` over `(g0_ij, g1_ij, wits_ij)`! -/
def streamJ (p : Nat) (orbTree : QTree (List Nat)) (rcList : List Int) (pi : List Nat) :
    Nat → List (Int × Int × List Nat) → (Bool × QTree (List (Nat × Int))) → (Bool × QTree (List (Nat × Int)))
  | _, [], st => st
  | j, (gv0, gv1, ws) :: rest, st =>
    let st' :=
      if gv0 == 0 && gv1 == 0 then st
      else streamT p orbTree pi (basisPat p j) gv0 gv1 0 rcList ws st
    streamJ p orbTree rcList pi (j + 1) rest st'

theorem streamJ_sound {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbTree : QTree (List Nat)) (rcList : List Int) (pi : List Nat) :
    ∀ (j0 : Nat) (row : List (Int × Int × List Nat)) (st : Bool × QTree (List (Nat × Int))),
      (streamJ p orbTree rcList pi j0 row st).1 = true →
      st.1 = true ∧
      QTreeNat.evalOrb (streamJ p orbTree rcList pi j0 row st).2 orbTree (μAvg p μ) =
        listSumInt ((List.range row.length).map (fun dj =>
          let e := row[dj]!
          listSumInt ((List.range rcList.length).map (fun t =>
            (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (pi ++ shiftRes p t (basisPat p (j0 + dj))))))) +
        QTreeNat.evalOrb st.2 orbTree (μAvg p μ) := by
  intro j0 row
  induction row generalizing j0 with
  | nil =>
    intro st hok
    simp only [streamJ] at hok ⊢
    exact ⟨hok, by simp [listSumInt]⟩
  | cons entry rest ih =>
    rcases entry with ⟨gv0, gv1, ws⟩
    intro st hok
    simp only [streamJ] at hok ⊢
    have ⟨hst1, heq1⟩ := ih (j0 + 1) _ hok
    have ⟨hst0, heq0⟩ : st.1 = true ∧
        QTreeNat.evalOrb
          (if (gv0 == 0 && gv1 == 0) = true then st
           else streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws st).2 orbTree (μAvg p μ) =
        listSumInt ((List.range rcList.length).map (fun t =>
          (gv0 + gv1 * rcList[t]!) * μAvg p μ (pi ++ shiftRes p t (basisPat p j0)))) +
        QTreeNat.evalOrb st.2 orbTree (μAvg p μ) := by
      by_cases hz : (gv0 == 0 && gv1 == 0) = true
      · simp only [hz, ↓reduceIte] at hst1 ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        refine ⟨hst1, ?_⟩
        have hsum0 : listSumInt ((List.range rcList.length).map (fun t =>
            (gv0 + gv1 * rcList[t]!) * μAvg p μ (pi ++ shiftRes p t (basisPat p j0)))) = 0 := by
          rw [listSumInt_range, sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
              sumNat_const, Int.mul_zero]
        rw [hsum0, Int.zero_add]
      · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
        have ⟨_, hst0', heq0'⟩ := streamT_sound hinv h orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws st hst1
        refine ⟨hst0', ?_⟩
        rw [heq0']
        congr 1
        refine listSumInt_map_congr (List.range rcList.length) _ _ (fun t _ => by simp)
    refine ⟨hst0, ?_⟩
    rw [heq1, heq0]
    simp only [List.length_cons]
    rw [listSumInt_range_succ_zero rest.length (fun dj =>
          let e := ((gv0, gv1, ws) :: rest)[dj]!
          listSumInt ((List.range rcList.length).map (fun t =>
            (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (pi ++ shiftRes p t (basisPat p (j0 + dj))))))]
    simp only [Nat.add_zero, getElem!_pos ((gv0, gv1, ws) :: rest) 0 (by simp), List.getElem_cons_zero]
    have htail :
        listSumInt ((List.range rest.length).map (fun dj =>
          let e := rest[dj]!
          listSumInt ((List.range rcList.length).map (fun t =>
            (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (pi ++ shiftRes p t (basisPat p (j0 + 1 + dj))))))) =
        listSumInt ((List.range rest.length).map (fun dj =>
          let e := ((gv0, gv1, ws) :: rest)[dj + 1]!
          listSumInt ((List.range rcList.length).map (fun t =>
            (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (pi ++ shiftRes p t (basisPat p (j0 + (dj + 1)))))))) := by
      refine listSumInt_map_congr (List.range rest.length) _ _ (fun dj hdj => ?_)
      have hlt : dj < rest.length := List.mem_range.mp hdj
      have h1 : ((gv0, gv1, ws) :: rest)[dj + 1]! = rest[dj]! := by
        rw [getElem!_pos ((gv0, gv1, ws) :: rest) (dj + 1) (by simp; omega), getElem!_pos rest dj hlt]; rfl
      have h2 : j0 + 1 + dj = j0 + (dj + 1) := by omega
      rw [h1, h2]
    rw [htail]
    dsimp only
    omega

/-- Stream `i = 0..M-1` over rows! -/
def streamI (p : Nat) (orbTree : QTree (List Nat)) (rcList : List Int) :
    Nat → List (List (Int × Int × List Nat)) → (Bool × QTree (List (Nat × Int))) → (Bool × QTree (List (Nat × Int)))
  | _, [], st => st
  | i, row :: rows, st =>
    let st' := streamJ p orbTree rcList (basisPat p i) 0 row st
    streamI p orbTree rcList (i + 1) rows st'

theorem streamI_sound {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbTree : QTree (List Nat)) (rcList : List Int) :
    ∀ (i0 : Nat) (rows : List (List (Int × Int × List Nat))) (st : Bool × QTree (List (Nat × Int))),
      (streamI p orbTree rcList i0 rows st).1 = true →
      st.1 = true ∧
      QTreeNat.evalOrb (streamI p orbTree rcList i0 rows st).2 orbTree (μAvg p μ) =
        listSumInt ((List.range rows.length).map (fun di =>
          let row := rows[di]!
          listSumInt ((List.range row.length).map (fun j =>
            let e := row[j]!
            listSumInt ((List.range rcList.length).map (fun t =>
              (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (basisPat p (i0 + di) ++ shiftRes p t (basisPat p j)))))))) +
        QTreeNat.evalOrb st.2 orbTree (μAvg p μ) := by
  intro i0 rows
  induction rows generalizing i0 with
  | nil =>
    intro st hok
    simp only [streamI] at hok ⊢
    exact ⟨hok, by simp [listSumInt]⟩
  | cons row rows ih =>
    intro st hok
    simp only [streamI] at hok ⊢
    have ⟨hst1, heq1⟩ := ih (i0 + 1) _ hok
    have ⟨hst0, heq0⟩ := streamJ_sound hinv h orbTree rcList (basisPat p i0) 0 row st hst1
    refine ⟨hst0, ?_⟩
    rw [heq1, heq0]
    simp only [List.length_cons]
    rw [listSumInt_range_succ_zero rows.length (fun di =>
          let rw0 := (row :: rows)[di]!
          listSumInt ((List.range rw0.length).map (fun j =>
            let e := rw0[j]!
            listSumInt ((List.range rcList.length).map (fun t =>
              (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (basisPat p (i0 + di) ++ shiftRes p t (basisPat p j)))))))]
    simp only [Nat.add_zero, getElem!_pos (row :: rows) 0 (by simp), List.getElem_cons_zero]
    have hhead :
        listSumInt ((List.range row.length).map (fun j =>
          let e := row[j]!
          listSumInt ((List.range rcList.length).map (fun t =>
            (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (basisPat p i0 ++ shiftRes p t (basisPat p (0 + j))))))) =
        listSumInt ((List.range row.length).map (fun j =>
          let e := row[j]!
          listSumInt ((List.range rcList.length).map (fun t =>
            (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (basisPat p i0 ++ shiftRes p t (basisPat p j)))))) := by
      refine listSumInt_map_congr (List.range row.length) _ _ (fun j _ => by simp)
    have htail :
        listSumInt ((List.range rows.length).map (fun di =>
          let rw0 := rows[di]!
          listSumInt ((List.range rw0.length).map (fun j =>
            let e := rw0[j]!
            listSumInt ((List.range rcList.length).map (fun t =>
              (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (basisPat p (i0 + 1 + di) ++ shiftRes p t (basisPat p j)))))))) =
        listSumInt ((List.range rows.length).map (fun di =>
          let rw0 := (row :: rows)[di + 1]!
          listSumInt ((List.range rw0.length).map (fun j =>
            let e := rw0[j]!
            listSumInt ((List.range rcList.length).map (fun t =>
              (e.1 + e.2.1 * rcList[t]!) * μAvg p μ (basisPat p (i0 + (di + 1)) ++ shiftRes p t (basisPat p j)))))))) := by
      refine listSumInt_map_congr (List.range rows.length) _ _ (fun di hdi => ?_)
      have hlt : di < rows.length := List.mem_range.mp hdi
      have h1 : (row :: rows)[di + 1]! = rows[di]! := by
        rw [getElem!_pos (row :: rows) (di + 1) (by simp; omega), getElem!_pos rows di hlt]; rfl
      have h2 : i0 + 1 + di = i0 + (di + 1) := by omega
      rw [h1, h2]
    rw [hhead, htail]
    dsimp only
    omega

/-- Stream linear terms `i = 0..M-1`. -/
def streamLin (p : Nat) (orbTree : QTree (List Nat)) :
    Nat → List (Int × Nat) → (Bool × QTree (List (Nat × Int))) → (Bool × QTree (List (Nat × Int)))
  | _, [], st => st
  | i, (coeff, code) :: rest, st =>
    let st' := addStreamTerm p orbTree st coeff (basisPat p i) code
    streamLin p orbTree (i + 1) rest st'

theorem streamLin_sound {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbTree : QTree (List Nat)) :
    ∀ (i0 : Nat) (L : List (Int × Nat)) (st : Bool × QTree (List (Nat × Int))),
      (streamLin p orbTree i0 L st).1 = true →
      st.1 = true ∧
      QTreeNat.evalOrb (streamLin p orbTree i0 L st).2 orbTree (μAvg p μ) =
        listSumInt ((List.range L.length).map (fun di =>
          L[di]!.1 * μAvg p μ (basisPat p (i0 + di)))) +
        QTreeNat.evalOrb st.2 orbTree (μAvg p μ) := by
  intro i0 L
  induction L generalizing i0 with
  | nil =>
    intro st hok
    simp only [streamLin] at hok ⊢
    exact ⟨hok, by simp [listSumInt]⟩
  | cons entry rest ih =>
    rcases entry with ⟨coeff, code⟩
    intro st hok
    simp only [streamLin] at hok ⊢
    have ⟨hst1, heq1⟩ := ih (i0 + 1) _ hok
    have ⟨hst0, heq0⟩ := addStreamTerm_sound hinv h orbTree st coeff (basisPat p i0) code hst1
    refine ⟨hst0, ?_⟩
    rw [heq1, heq0]
    simp only [List.length_cons]
    rw [listSumInt_range_succ_zero rest.length (fun di =>
          ((coeff, code) :: rest)[di]!.1 * μAvg p μ (basisPat p (i0 + di)))]
    simp only [Nat.add_zero, getElem!_pos ((coeff, code) :: rest) 0 (by simp), List.getElem_cons_zero]
    have htail :
        listSumInt ((List.range rest.length).map (fun di =>
          rest[di]!.1 * μAvg p μ (basisPat p (i0 + 1 + di)))) =
        listSumInt ((List.range rest.length).map (fun di =>
          ((coeff, code) :: rest)[di + 1]!.1 * μAvg p μ (basisPat p (i0 + (di + 1))))) := by
      refine listSumInt_map_congr (List.range rest.length) _ _ (fun di hdi => ?_)
      have hlt : di < rest.length := List.mem_range.mp hdi
      have h1 : ((coeff, code) :: rest)[di + 1]! = rest[di]! := by
        rw [getElem!_pos ((coeff, code) :: rest) (di + 1) (by simp; omega), getElem!_pos rest di hlt]; rfl
      have h2 : i0 + 1 + di = i0 + (di + 1) := by omega
      rw [h1, h2]
    rw [htail]
    omega

/-! ### 3. Streaming Certificate Bundle & Master Soundness Theorems -/

structure StreamSosCert where
  cert : CyclicSosCert
  orbTree : QTree (List Nat)
  rcList : List Int
  c0 : Int
  linList : List (Int × Nat)
  triRows : List (List (Int × Int × List Nat))

def checkRcList (p : Nat) (cVec : Array Int) : Nat → List Int → Bool
  | t, [] => t == p
  | t, r :: rs => (r == sumNat p (fun m => cVec[m]! * cVec[(m + t) % p]!)) && checkRcList p cVec (t + 1) rs

private theorem checkRcList_sound (p : Nat) (cVec : Array Int) :
    ∀ t0 (rs : List Int), checkRcList p cVec t0 rs = true →
      t0 + rs.length = p ∧
      ∀ dt, dt < rs.length → rs[dt]! = sumNat p (fun m => cVec[m]! * cVec[(m + (t0 + dt)) % p]!) := by
  intro t0 rs
  induction rs generalizing t0 with
  | nil =>
    intro h; unfold checkRcList at h; simp only [beq_iff_eq] at h
    exact ⟨by simpa using h, fun dt hdt => by simp at hdt⟩
  | cons r rs ih =>
    intro h; unfold checkRcList at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ⟨hlen, hall⟩ := ih (t0 + 1) h.2
    refine ⟨by simp; omega, fun dt hdt => ?_⟩
    cases dt with
    | zero =>
      rw [getElem!_pos (r :: rs) 0 (by simp), List.getElem_cons_zero, Nat.add_zero]
      exact h.1
    | succ k =>
      have hk : k < rs.length := by simp at hdt; omega
      rw [getElem!_pos (r :: rs) (k + 1) hdt, List.getElem_cons_succ]
      have h1 := hall k hk
      rw [getElem!_pos rs k hk] at h1
      have heq : t0 + 1 + k = t0 + (k + 1) := by omega
      rw [← heq]; exact h1

def checkLinList (p M : Nat) (blk0 : List (Array Int)) : Nat → List (Int × Nat) → Bool
  | i, [] => i == M
  | i, (coeff, _) :: rest =>
    (coeff == (2 : Int) * (p : Int) * gramEntry blk0 0 (1 + i)) && checkLinList p M blk0 (i + 1) rest

private theorem checkLinList_sound (p M : Nat) (blk0 : List (Array Int)) :
    ∀ i0 (L : List (Int × Nat)), checkLinList p M blk0 i0 L = true →
      i0 + L.length = M ∧
      ∀ di, di < L.length → L[di]!.1 = (2 : Int) * (p : Int) * gramEntry blk0 0 (1 + (i0 + di)) := by
  intro i0 L
  induction L generalizing i0 with
  | nil =>
    intro h; unfold checkLinList at h; simp only [beq_iff_eq] at h
    exact ⟨by simpa using h, fun di hdi => by simp at hdi⟩
  | cons entry rest ih =>
    rcases entry with ⟨coeff, code⟩
    intro h; unfold checkLinList at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ⟨hlen, hall⟩ := ih (i0 + 1) h.2
    refine ⟨by simp; omega, fun di hdi => ?_⟩
    cases di with
    | zero =>
      rw [getElem!_pos ((coeff, code) :: rest) 0 (by simp), List.getElem_cons_zero, Nat.add_zero]
      exact h.1
    | succ k =>
      have hk : k < rest.length := by simp at hdi; omega
      rw [getElem!_pos ((coeff, code) :: rest) (k + 1) hdi, List.getElem_cons_succ]
      have h1 := hall k hk
      rw [getElem!_pos rest k hk] at h1
      have heq : i0 + 1 + k = i0 + (k + 1) := by omega
      rw [← heq]; exact h1

def checkRowList (p M : Nat) (blk0 blk1 : List (Array Int)) (i : Nat) :
    Nat → List (Int × Int × List Nat) → Bool
  | j, [] => j == M
  | j, (gv0, gv1, _) :: rest =>
    (gv0 == gramEntry blk0 (1 + i) (1 + j) * (p : Int)) &&
    (gv1 == gramEntry blk1 i j) &&
    checkRowList p M blk0 blk1 i (j + 1) rest

private theorem checkRowList_sound (p M : Nat) (blk0 blk1 : List (Array Int)) (i : Nat) :
    ∀ j0 (row : List (Int × Int × List Nat)), checkRowList p M blk0 blk1 i j0 row = true →
      j0 + row.length = M ∧
      ∀ dj, dj < row.length →
        row[dj]!.1 = gramEntry blk0 (1 + i) (1 + (j0 + dj)) * (p : Int) ∧
        row[dj]!.2.1 = gramEntry blk1 i (j0 + dj) := by
  intro j0 row
  induction row generalizing j0 with
  | nil =>
    intro h; unfold checkRowList at h; simp only [beq_iff_eq] at h
    exact ⟨by simpa using h, fun dj hdj => by simp at hdj⟩
  | cons entry rest ih =>
    rcases entry with ⟨gv0, gv1, ws⟩
    intro h; unfold checkRowList at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ⟨hlen, hall⟩ := ih (j0 + 1) h.2
    refine ⟨by simp; omega, fun dj hdj => ?_⟩
    cases dj with
    | zero =>
      rw [getElem!_pos ((gv0, gv1, ws) :: rest) 0 (by simp), List.getElem_cons_zero, Nat.add_zero]
      exact h.1
    | succ k =>
      have hk : k < rest.length := by simp at hdj; omega
      rw [getElem!_pos ((gv0, gv1, ws) :: rest) (k + 1) hdj, List.getElem_cons_succ]
      have h1 := hall k hk
      rw [getElem!_pos rest k hk] at h1
      have heq : j0 + 1 + k = j0 + (k + 1) := by omega
      rw [← heq]; exact h1

def checkTriRows (p M : Nat) (blk0 blk1 : List (Array Int)) :
    Nat → List (List (Int × Int × List Nat)) → Bool
  | i, [] => i == M
  | i, row :: rows =>
    checkRowList p M blk0 blk1 i 0 row && checkTriRows p M blk0 blk1 (i + 1) rows

private theorem checkTriRows_sound (p M : Nat) (blk0 blk1 : List (Array Int)) :
    ∀ i0 (rows : List (List (Int × Int × List Nat))), checkTriRows p M blk0 blk1 i0 rows = true →
      i0 + rows.length = M ∧
      ∀ di, di < rows.length →
        rows[di]!.length = M ∧
        ∀ j, j < M →
          rows[di]![j]!.1 = gramEntry blk0 (1 + (i0 + di)) (1 + j) * (p : Int) ∧
          rows[di]![j]!.2.1 = gramEntry blk1 (i0 + di) j := by
  intro i0 rows
  induction rows generalizing i0 with
  | nil =>
    intro h; unfold checkTriRows at h; simp only [beq_iff_eq] at h
    exact ⟨by simpa using h, fun di hdi => by simp at hdi⟩
  | cons row rows ih =>
    intro h; unfold checkTriRows at h; simp only [Bool.and_eq_true] at h
    have ⟨hrlen, hrhall⟩ := checkRowList_sound p M blk0 blk1 i0 0 row h.1
    have ⟨hlen, hall⟩ := ih (i0 + 1) h.2
    refine ⟨by simp; omega, fun di hdi => ?_⟩
    cases di with
    | zero =>
      rw [getElem!_pos (row :: rows) 0 (by simp), List.getElem_cons_zero, Nat.add_zero]
      refine ⟨by omega, fun j hj => ?_⟩
      simpa using hrhall j (by omega)
    | succ k =>
      have hk : k < rows.length := by simp at hdi; omega
      rw [getElem!_pos (row :: rows) (k + 1) hdi, List.getElem_cons_succ]
      have h1 := hall k hk
      rw [getElem!_pos rows k hk] at h1
      have heq : i0 + 1 + k = i0 + (k + 1) := by omega
      rw [← heq]; exact h1

def checkStreamPrecomp (sc : StreamSosCert) : Bool :=
  let p := sc.cert.p
  let M := (p - 1) / 2 + 1
  (sc.orbTree.getOrb 0).isEmpty &&
  (sc.c0 == gramEntry sc.cert.blk0 0 0) &&
  checkRcList p sc.cert.cVec 0 sc.rcList &&
  checkLinList p M sc.cert.blk0 0 sc.linList &&
  checkTriRows p M sc.cert.blk0 sc.cert.blk1 0 sc.triRows

def accumCertStream (sc : StreamSosCert) : Bool × QTree (List (Nat × Int)) :=
  let p := sc.cert.p
  let st0 : Bool × QTree (List (Nat × Int)) := (true, QTreeNat.addAt 0 0 sc.c0 QTreeNat.empty)
  let st1 := streamLin p sc.orbTree 0 sc.linList st0
  streamI p sc.orbTree sc.rcList 0 sc.triRows st1

theorem accumCertStream_nonneg {D : Nat} {μ : List Nat → Int}
    (sc : StreamSosCert)
    (hinv : ValidInvTab sc.cert.p sc.cert.invTab)
    (hpc : checkStreamPrecomp sc = true)
    (h : FeasibleL2Cyclic sc.cert.p D μ)
    (hok : (accumCertStream sc).1 = true) :
    0 ≤ evalAssoc (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertStream sc).2)) (μAvg sc.cert.p μ) := by
  rw [evalAssoc_toRepAssocOrb, QTreeNat.evalAssocOrb_toList]
  have hfast := evalBuckets_accumCertFast_nonneg sc.cert hinv h
  unfold checkStreamPrecomp at hpc
  dsimp only at hpc
  simp only [Bool.and_eq_true, beq_iff_eq] at hpc
  obtain ⟨⟨⟨⟨horb0, hc0_eq⟩, hrc_b⟩, hlin_b⟩, htri_b⟩ := hpc
  let p := sc.cert.p
  let M := (p - 1) / 2 + 1
  have horb0_nil : sc.orbTree.getOrb 0 = [] := List.isEmpty_iff.mp horb0
  have ⟨hrc_len, hrc_at⟩ := checkRcList_sound p sc.cert.cVec 0 sc.rcList hrc_b
  have ⟨hlin_len, hlin_at⟩ := checkLinList_sound p M sc.cert.blk0 0 sc.linList hlin_b
  have ⟨htri_len, htri_at⟩ := checkTriRows_sound p M sc.cert.blk0 sc.cert.blk1 0 sc.triRows htri_b
  simp only [Nat.zero_add] at hrc_len hlin_len htri_len
  unfold accumCertStream at hok ⊢
  dsimp only at hok ⊢
  have ⟨hok1, heqI⟩ := streamI_sound hinv h sc.orbTree sc.rcList 0 sc.triRows _ hok
  have ⟨_, heqL⟩ := streamLin_sound hinv h sc.orbTree 0 sc.linList _ hok1
  have heq0 : QTreeNat.evalOrb (QTreeNat.addAt 0 0 sc.c0 QTreeNat.empty) sc.orbTree (μAvg p μ) =
      gramEntry sc.cert.blk0 0 0 * μAvg p μ [] := by
    rw [QTreeNat.evalOrb_addAt, QTreeNat.evalOrb_empty, horb0_nil, hc0_eq, Int.add_zero]
  -- Match directly against `evalBuckets (accumCertFast sc.cert) (μAvg p μ)`!
  have hfast_eq : evalBuckets (accumCertFast sc.cert) (μAvg p μ) =
      gramEntry sc.cert.blk0 0 0 * μAvg p μ [] +
      sumNat M (fun i => ((2 : Int) * (p : Int) * gramEntry sc.cert.blk0 0 (1 + i)) * μAvg p μ (basisPat p i)) +
      sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
        (gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry sc.cert.blk1 i j * (autoCorr p sc.cert.cVec)[t]!) *
          μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    have h0_sz : emptyBuckets.size = 256 := emptyBuckets_size
    have hbs0_sz : (addBucketTerm p sc.cert.invTab emptyBuckets (gramEntry sc.cert.blk0 0 0) []).size = 256 := by
      rw [addBucketTerm_size, h0_sz]
    have hbs1_sz : (foldNatB M (addBucketTerm p sc.cert.invTab emptyBuckets (gramEntry sc.cert.blk0 0 0) [])
        (fun b i => addBucketTerm p sc.cert.invTab b
          ((2 : Int) * (p : Int) * gramEntry sc.cert.blk0 0 (1 + i)) (basisPat p i))).size = 256 :=
      foldNatB_size M _ _ (fun a i _ ha => by rw [addBucketTerm_size, ha]) hbs0_sz
    unfold accumCertFast
    dsimp only
    rw [evalBuckets_foldNatB M _ _
          (fun i => sumNat M (fun j => sumNat p (fun t =>
            (gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry sc.cert.blk1 i j * (autoCorr p sc.cert.cVec)[t]!) *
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
                (gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry sc.cert.blk1 i j * (autoCorr p sc.cert.cVec)[t]!) *
                  μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))
              (μAvg p μ)
              (fun a2 j _ ha2 => by
                split
                · exact ha2
                · exact foldNatB_size p a2 _ (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3]) ha2)
              (fun a2 j _ ha2 => by
                by_cases hz : ((gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                               (gramEntry sc.cert.blk1 i j == 0)) = true
                · rw [hz]; simp only [↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hsum0 : sumNat p (fun t =>
                      (gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry sc.cert.blk1 i j * (autoCorr p sc.cert.cVec)[t]!) *
                        μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))) = 0 := by
                    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
                        sumNat_const, Int.mul_zero]
                  rw [hsum0, Int.zero_add]
                · have hzf : ((gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                              (gramEntry sc.cert.blk1 i j == 0)) = false := by
                    cases h' : ((gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                                (gramEntry sc.cert.blk1 i j == 0))
                    · rfl
                    · exact False.elim (hz h')
                  rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact evalBuckets_foldNatB p a2 _ _ (μAvg p μ)
                    (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3])
                    (fun a3 t _ ha3 => evalBuckets_addBucketTerm hinv h a3 ha3 _ _) ha2)
              ha1)
          hbs1_sz]
    rw [evalBuckets_foldNatB M _ _
          (fun i => ((2 : Int) * (p : Int) * gramEntry sc.cert.blk0 0 (1 + i)) * μAvg p μ (basisPat p i))
          (μAvg p μ)
          (fun a i _ ha => by rw [addBucketTerm_size, ha])
          (fun a i _ ha => evalBuckets_addBucketTerm hinv h a ha _ _)
          hbs0_sz]
    rw [evalBuckets_addBucketTerm hinv h emptyBuckets h0_sz _ _, evalBuckets_empty, Int.add_zero]
    dsimp only [p, M]
    omega
  have hlin_sum :
      listSumInt ((List.range sc.linList.length).map (fun di =>
        sc.linList[di]!.1 * μAvg p μ (basisPat p (0 + di)))) =
      sumNat M (fun i => ((2 : Int) * (p : Int) * gramEntry sc.cert.blk0 0 (1 + i)) * μAvg p μ (basisPat p i)) := by
    rw [hlin_len, listSumInt_range]
    refine sumNat_congr (fun i hi => ?_)
    have h1 := hlin_at i (by omega)
    simp only [Nat.zero_add] at h1 ⊢
    rw [h1]
  have hrc_auto : ∀ t, t < p → sc.rcList[t]! = (autoCorr p sc.cert.cVec)[t]! := by
    intro t ht
    have h1 := hrc_at t (by omega)
    simp only [Nat.zero_add] at h1
    have h2 : (autoCorr p sc.cert.cVec)[t]! =
        sumNat p (fun m => sc.cert.cVec[m]! * sc.cert.cVec[(m + t) % p]!) := by
      unfold autoCorr
      rw [getElem!_pos _ t (by simp; exact ht)]
      simp
    rw [h1, h2]
  have htri_sum :
      listSumInt ((List.range sc.triRows.length).map (fun di =>
        let row := sc.triRows[di]!
        listSumInt ((List.range row.length).map (fun j =>
          let e := row[j]!
          listSumInt ((List.range sc.rcList.length).map (fun t =>
            (e.1 + e.2.1 * sc.rcList[t]!) * μAvg p μ (basisPat p (0 + di) ++ shiftRes p t (basisPat p j)))))))) =
      sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
        (gramEntry sc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry sc.cert.blk1 i j * (autoCorr p sc.cert.cVec)[t]!) *
          μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    rw [htri_len, listSumInt_range]
    refine sumNat_congr (fun i hi => ?_)
    have ⟨hrlen, hrvals⟩ := htri_at i (by omega)
    simp only [Nat.zero_add] at hrvals ⊢
    rw [hrlen, listSumInt_range]
    refine sumNat_congr (fun j hj => ?_)
    obtain ⟨hg0, hg1⟩ := hrvals j hj
    rw [hrc_len, listSumInt_range]
    refine sumNat_congr (fun t ht => ?_)
    rw [hg0, hg1, hrc_auto t ht]
  rw [heqI, heqL, heq0, hlin_sum, htri_sum]
  dsimp only [p, M] at hfast hfast_eq ⊢
  omega

def verifyCertBothStream (sc : StreamSosCert) (num den : Int) (cap : Nat) : Bool :=
  if !checkInvTab sc.cert.p sc.cert.invTab then false
  else if !checkStreamPrecomp sc then false
  else if !(0 < den) then false
  else
    let st := accumCertStream sc
    if !st.1 then false
    else
      let (ok, c0, c1, sL2, sCap) := summarizeAcc (toRepAssocOrb sc.orbTree (QTreeNat.toList st.2))
      let dLin := -c1
      ok && decide (0 < dLin) &&
        decide ((sc.cert.p : Int) * (c0 + sL2) * den ≤ num * dLin) &&
        decide ((sc.cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

theorem agl_sos_bound_L2_stream (sc : StreamSosCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothStream sc num den cap = true)
    {D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic sc.cert.p D μ) :
    den * sumObj sc.cert.p μ ≤ num * (D : Int) := by
  unfold verifyCertBothStream at hcheck
  cases hinvb : checkInvTab sc.cert.p sc.cert.invTab
  · simp [hinvb] at hcheck
  · simp only [hinvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hpc : checkStreamPrecomp sc
    · simp [hpc] at hcheck
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hinv := validInvTab_of_check hinvb
      have hp : 3 ≤ sc.cert.p := hinv.1
      by_cases hden : (0 < den)
      · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hst : (accumCertStream sc).1
        · simp [hst] at hcheck
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          have hnn := accumCertStream_nonneg sc hinv hpc h hst
          have hbd := summarizeAcc_bound_L2 hinv h (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertStream sc).2))
          generalize hs : summarizeAcc (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertStream sc).2)) = s at hcheck hbd
          rcases s with ⟨ok, c0, c1, sL2, sCap⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hok, hdLin⟩, hineq⟩, _⟩ := hcheck
          have hbd' := hbd hok
          have hcomb : 0 ≤ (c0 + sL2) * ((sc.cert.p * (sc.cert.p - 1) * D : Nat) : Int) +
                           c1 * (((sc.cert.p - 1 : Nat) : Int) * sumObj sc.cert.p μ) := Int.le_trans hnn hbd'
          have hp1 : (0 : Int) < ((sc.cert.p - 1 : Nat) : Int) := by omega
          have hfac : ((sc.cert.p - 1 : Nat) : Int) * ((-c1) * sumObj sc.cert.p μ) ≤
                      ((sc.cert.p - 1 : Nat) : Int) * ((sc.cert.p : Int) * (c0 + sL2) * (D : Int)) := by
            have eL : ((sc.cert.p - 1 : Nat) : Int) * ((-c1) * sumObj sc.cert.p μ) =
                      -(c1 * (((sc.cert.p - 1 : Nat) : Int) * sumObj sc.cert.p μ)) := by
              rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
            have eR : ((sc.cert.p - 1 : Nat) : Int) * ((sc.cert.p : Int) * (c0 + sL2) * (D : Int)) =
                      (c0 + sL2) * ((sc.cert.p * (sc.cert.p - 1) * D : Nat) : Int) := by
              push_cast; ac_rfl
            rw [eL, eR]; omega
          have hcore : (-c1) * sumObj sc.cert.p μ ≤ (sc.cert.p : Int) * (c0 + sL2) * (D : Int) :=
            int_le_of_mul_pos_left hp1 hfac
          have h1 := Int.mul_le_mul_of_nonneg_left hcore (by omega : 0 ≤ den)
          have h2 := Int.mul_le_mul_of_nonneg_right hineq (Int.natCast_nonneg D)
          have h3 : (-c1) * (den * sumObj sc.cert.p μ) ≤ (-c1) * (num * (D : Int)) := by
            have eA : (-c1) * (den * sumObj sc.cert.p μ) = den * ((-c1) * sumObj sc.cert.p μ) := by ac_rfl
            have eB : den * ((sc.cert.p : Int) * (c0 + sL2) * (D : Int)) =
                      (sc.cert.p : Int) * (c0 + sL2) * den * (D : Int) := by ac_rfl
            have eC : (-c1) * (num * (D : Int)) = num * (-c1) * (D : Int) := by ac_rfl
            rw [eA, eC]; rw [eB] at h1; exact Int.le_trans h1 h2
          exact int_le_of_mul_pos_left hdLin h3
      · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
        exact Bool.noConfusion hcheck

theorem agl_sos_bound_cap3_stream (sc : StreamSosCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothStream sc num den cap = true)
    {S : Fin sc.cert.p → Bool} (hfree : Cyclic3APFree sc.cert.p S) :
    cyclicCard sc.cert.p S ≤ cap := by
  unfold verifyCertBothStream at hcheck
  cases hinvb : checkInvTab sc.cert.p sc.cert.invTab
  · simp [hinvb] at hcheck
  · simp only [hinvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hpc : checkStreamPrecomp sc
    · simp [hpc] at hcheck
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hinv := validInvTab_of_check hinvb
      have hp : 3 ≤ sc.cert.p := hinv.1
      by_cases hden : (0 < den)
      · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hst : (accumCertStream sc).1
        · simp [hst] at hcheck
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          have h := integral_L2Cyclic_feasible hp hfree
          have hnn := accumCertStream_nonneg sc hinv hpc h hst
          have hbd := summarizeAcc_bound_cap3 hinv hfree (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertStream sc).2))
          generalize hs : summarizeAcc (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertStream sc).2)) = s at hcheck hbd
          rcases s with ⟨ok, c0, c1, sL2, sCap⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨_, hdLin⟩, _⟩, hineq⟩ := hcheck
          have hcomb : 0 ≤ (c0 + sCap) * ((sc.cert.p * (sc.cert.p - 1) : Nat) : Int) +
                           c1 * (((sc.cert.p - 1 : Nat) : Int) * (cyclicCard sc.cert.p S : Int)) :=
            Int.le_trans hnn hbd
          have hp1 : (0 : Int) < ((sc.cert.p - 1 : Nat) : Int) := by omega
          have hfac : ((sc.cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard sc.cert.p S : Int)) ≤
                      ((sc.cert.p - 1 : Nat) : Int) * ((sc.cert.p : Int) * (c0 + sCap)) := by
            have eL : ((sc.cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard sc.cert.p S : Int)) =
                      -(c1 * (((sc.cert.p - 1 : Nat) : Int) * (cyclicCard sc.cert.p S : Int))) := by
              rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
            have eR : ((sc.cert.p - 1 : Nat) : Int) * ((sc.cert.p : Int) * (c0 + sCap)) =
                      (c0 + sCap) * ((sc.cert.p * (sc.cert.p - 1) : Nat) : Int) := by
              push_cast; ac_rfl
            rw [eL, eR]; omega
          have hcore : (-c1) * (cyclicCard sc.cert.p S : Int) ≤ (sc.cert.p : Int) * (c0 + sCap) :=
            int_le_of_mul_pos_left hp1 hfac
          have hlt : (-c1) * (cyclicCard sc.cert.p S : Int) < (-c1) * ((cap + 1 : Nat) : Int) := by
            have eR : (-c1) * ((cap + 1 : Nat) : Int) = ((cap + 1 : Nat) : Int) * (-c1) := by ac_rfl
            rw [eR]; exact Int.lt_of_le_of_lt hcore hineq
          have hlt_int : (cyclicCard sc.cert.p S : Int) < ((cap + 1 : Nat) : Int) :=
            int_lt_of_mul_pos_left hdLin hlt
          omega
      · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
        exact Bool.noConfusion hcheck

end NeonSpectralSos
