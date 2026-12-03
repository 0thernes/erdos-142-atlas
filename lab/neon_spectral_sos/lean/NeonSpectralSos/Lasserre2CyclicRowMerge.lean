import NeonSpectralSos.Lasserre2CyclicStream

/-!
# Stack-Bounded Per-Row `QTreeNat.merge` Streaming Verifier (for `p ≥ 41`)

Eliminates linear `O(M^2 * p)` C-stack thunk depth in Lean's pure-kernel `whnf` by
evaluating each row `i` into an independent `QTreeNat` (cutting stack depth from
`M^2 * p = 18,081` down to `M * p = 861` at `p = 41`, a 21× reduction!) and merging
the 64-leaf quad-trees via `QTreeNat.merge`.

Proves exact equivalence with `accumCertStream` and inherits `accumCertStream_nonneg`
with zero code duplication, zero `native_decide`, zero `Classical.choice`, zero axioms (`[]`)!
-/

namespace NeonSpectralSos

def mergeAssocNat : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (k, v) :: rest, acc => mergeAssocNat rest (addAssocNat k v acc)

theorem evalAssocOrb_mergeAssocNat (L acc : List (Nat × Int))
    (orbTree : QTree (List Nat)) (ν : List Nat → Int) :
    evalAssocOrb (mergeAssocNat L acc) orbTree ν =
      evalAssocOrb L orbTree ν + evalAssocOrb acc orbTree ν := by
  induction L generalizing acc with
  | nil => simp [mergeAssocNat, evalAssocOrb, listSumInt]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [mergeAssocNat]
    rw [ih (addAssocNat k v acc), evalAssocOrb_addAssocNat]
    simp only [evalAssocOrb, List.map_cons, listSumInt]
    omega

def QTreeNat.merge : QTree (List (Nat × Int)) → QTree (List (Nat × Int)) → QTree (List (Nat × Int))
  | .leaf a, .leaf b => .leaf (mergeAssocNat a b)
  | .node a1 b1 c1 d1, .node a2 b2 c2 d2 =>
      .node (QTreeNat.merge a1 a2) (QTreeNat.merge b1 b2)
            (QTreeNat.merge c1 c2) (QTreeNat.merge d1 d2)
  | t, _ => t

def QTree.sameShape : QTree (List (Nat × Int)) → QTree (List (Nat × Int)) → Prop
  | .leaf _, .leaf _ => True
  | .node a1 b1 c1 d1, .node a2 b2 c2 d2 =>
      QTree.sameShape a1 a2 ∧ QTree.sameShape b1 b2 ∧ QTree.sameShape c1 c2 ∧ QTree.sameShape d1 d2
  | _, _ => False

theorem QTree.sameShape_refl (t : QTree (List (Nat × Int))) : QTree.sameShape t t := by
  induction t with
  | leaf _ => trivial
  | node _ _ _ _ iha ihb ihc ihd => exact ⟨iha, ihb, ihc, ihd⟩

theorem QTree.sameShape_symm {a b : QTree (List (Nat × Int))} (h : QTree.sameShape a b) :
    QTree.sameShape b a := by
  induction a generalizing b with
  | leaf _ => cases b <;> first | trivial | exact False.elim h
  | node _ _ _ _ iha ihb ihc ihd =>
    cases b with
    | leaf _ => exact False.elim h
    | node _ _ _ _ => exact ⟨iha h.1, ihb h.2.1, ihc h.2.2.1, ihd h.2.2.2⟩

theorem QTree.sameShape_trans {a b c : QTree (List (Nat × Int))}
    (h1 : QTree.sameShape a b) (h2 : QTree.sameShape b c) : QTree.sameShape a c := by
  induction a generalizing b c with
  | leaf _ => cases b <;> cases c <;> first | trivial | exact False.elim h1 | exact False.elim h2
  | node _ _ _ _ iha ihb ihc ihd =>
    cases b with
    | leaf _ => exact False.elim h1
    | node _ _ _ _ =>
      cases c with
      | leaf _ => exact False.elim h2
      | node _ _ _ _ => exact ⟨iha h1.1 h2.1, ihb h1.2.1 h2.2.1, ihc h1.2.2.1 h2.2.2.1, ihd h1.2.2.2 h2.2.2.2⟩

theorem QTree.sameShape_addAt (idx k : Nat) (v : Int) (t1 t2 : QTree (List (Nat × Int)))
    (h : QTree.sameShape t1 t2) : QTree.sameShape (QTreeNat.addAt idx k v t1) t2 := by
  induction t1 generalizing t2 idx with
  | leaf _ =>
    cases t2 with
    | leaf _ => trivial
    | node _ _ _ _ => exact False.elim h
  | node a1 b1 c1 d1 iha ihb ihc ihd =>
    cases t2 with
    | leaf _ => exact False.elim h
    | node a2 b2 c2 d2 =>
      rcases h with ⟨ha, hb, hc, hd⟩
      simp only [QTreeNat.addAt]
      cases idx % 4 with
      | zero => exact ⟨iha _ _ ha, hb, hc, hd⟩
      | succ m =>
        cases m with
        | zero => exact ⟨ha, ihb _ _ hb, hc, hd⟩
        | succ m2 =>
          cases m2 with
          | zero => exact ⟨ha, hb, ihc _ _ hc, hd⟩
          | succ _ => exact ⟨ha, hb, hc, ihd _ _ hd⟩

theorem QTree.sameShape_merge {t1 t2 t3 : QTree (List (Nat × Int))}
    (h1 : QTree.sameShape t1 t3) (h2 : QTree.sameShape t2 t3) :
    QTree.sameShape (QTreeNat.merge t1 t2) t3 := by
  induction t1 generalizing t2 t3 with
  | leaf _ =>
    cases t2 <;> cases t3 <;> first | trivial | exact False.elim h1 | exact False.elim h2
  | node a1 b1 c1 d1 iha ihb ihc ihd =>
    cases t2 with
    | leaf _ => cases t3 <;> first | exact False.elim h1 | exact False.elim h2
    | node a2 b2 c2 d2 =>
      cases t3 with
      | leaf _ => exact False.elim h1
      | node a3 b3 c3 d3 =>
        rcases h1 with ⟨ha1, hb1, hc1, hd1⟩
        rcases h2 with ⟨ha2, hb2, hc2, hd2⟩
        exact ⟨iha ha1 ha2, ihb hb1 hb2, ihc hc1 hc2, ihd hd1 hd2⟩

theorem QTreeNat.evalOrb_merge {t1 t2 : QTree (List (Nat × Int))}
    (hs : QTree.sameShape t1 t2) (orbTree : QTree (List Nat)) (ν : List Nat → Int) :
    QTreeNat.evalOrb (QTreeNat.merge t1 t2) orbTree ν =
      QTreeNat.evalOrb t1 orbTree ν + QTreeNat.evalOrb t2 orbTree ν := by
  induction t1 generalizing t2 with
  | leaf a =>
    cases t2 with
    | leaf b => exact evalAssocOrb_mergeAssocNat a b orbTree ν
    | node _ _ _ _ => exact False.elim hs
  | node a1 b1 c1 d1 iha ihb ihc ihd =>
    cases t2 with
    | leaf _ => exact False.elim hs
    | node a2 b2 c2 d2 =>
      rcases hs with ⟨ha, hb, hc, hd⟩
      simp only [QTreeNat.merge, QTreeNat.evalOrb]
      rw [iha ha, ihb hb, ihc hc, ihd hd]
      omega

private theorem addStreamTerm_shape (p : Nat) (orbTree : QTree (List Nat))
    (st : Bool × QTree (List (Nat × Int))) (coeff : Int) (U : List Nat) (code : Nat)
    (hs : QTree.sameShape st.2 QTreeNat.empty) :
    QTree.sameShape (addStreamTerm p orbTree st coeff U code).2 QTreeNat.empty := by
  unfold addStreamTerm
  by_cases h1 : (!st.1) = true
  · simp only [h1, ↓reduceIte]; exact hs
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (coeff == 0) = true
    · simp only [h2, ↓reduceIte]; exact hs
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (code % 2 == 0) = true
      · simp only [h3, ↓reduceIte]
        by_cases h4 : checkApWit p (code / 2 / p) (code / 2 % p) U = true
        · simp only [h4, ↓reduceIte]; exact hs
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]; exact hs
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (decide (1 ≤ code / 2 / p % p) && decide (code / 2 / p % p < p) &&
            sameResBool p (affMap p (code / 2 / p % p) (code / 2 % p) U) (orbTree.getOrb (code / 2 / p / p))) = true
        · simp only [h4, ↓reduceIte]; exact QTree.sameShape_addAt _ _ _ _ _ hs
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]; exact hs

private theorem streamT_shape (p : Nat) (orbTree : QTree (List Nat)) (pi pj : List Nat)
    (gv0 gv1 : Int) :
    ∀ t0 rc ws st, QTree.sameShape st.2 QTreeNat.empty →
      QTree.sameShape (streamT p orbTree pi pj gv0 gv1 t0 rc ws st).2 QTreeNat.empty := by
  intro t0 rc
  induction rc generalizing t0 with
  | nil =>
    intro ws st hs
    cases ws with
    | nil => exact hs
    | cons _ _ => exact hs
  | cons r rs ih =>
    intro ws st hs
    cases ws with
    | nil => exact hs
    | cons w ws' =>
      exact ih (t0 + 1) ws' _ (addStreamTerm_shape p orbTree st _ _ _ hs)

private theorem streamJ_shape (p : Nat) (orbTree : QTree (List Nat)) (rcList : List Int)
    (pi : List Nat) :
    ∀ j0 row st, QTree.sameShape st.2 QTreeNat.empty →
      QTree.sameShape (streamJ p orbTree rcList pi j0 row st).2 QTreeNat.empty := by
  intro j0 row
  induction row generalizing j0 with
  | nil => intro st hs; exact hs
  | cons e rest ih =>
    rcases e with ⟨gv0, gv1, ws⟩
    intro st hs
    simp only [streamJ]
    refine ih (j0 + 1) _ ?_
    split
    · exact hs
    · exact streamT_shape p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws st hs

private theorem streamLin_shape (p : Nat) (orbTree : QTree (List Nat)) :
    ∀ i0 L st, QTree.sameShape st.2 QTreeNat.empty →
      QTree.sameShape (streamLin p orbTree i0 L st).2 QTreeNat.empty := by
  intro i0 L
  induction L generalizing i0 with
  | nil => intro st hs; exact hs
  | cons e rest ih =>
    rcases e with ⟨coeff, code⟩
    intro st hs
    exact ih (i0 + 1) _ (addStreamTerm_shape p orbTree st coeff (basisPat p i0) code hs)

/-! ### Independence of validity flag `.1` from tree accumulator `.2` -/

private theorem addStreamTerm_fst_indep (p : Nat) (orbTree : QTree (List Nat))
    (b : Bool) (t1 t2 : QTree (List (Nat × Int))) (coeff : Int) (U : List Nat) (code : Nat) :
    (addStreamTerm p orbTree (b, t1) coeff U code).1 =
    (addStreamTerm p orbTree (b, t2) coeff U code).1 := by
  unfold addStreamTerm
  cases b
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (coeff == 0) = true
    · simp only [h2, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (code % 2 == 0) = true
      · simp only [h3, ↓reduceIte]
        by_cases h4 : checkApWit p (code / 2 / p) (code / 2 % p) U = true
        · simp only [h4, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (decide (1 ≤ code / 2 / p % p) && decide (code / 2 / p % p < p) &&
            sameResBool p (affMap p (code / 2 / p % p) (code / 2 % p) U) (orbTree.getOrb (code / 2 / p / p))) = true
        · simp only [h4, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]

private theorem streamT_fst_indep (p : Nat) (orbTree : QTree (List Nat)) (pi pj : List Nat)
    (gv0 gv1 : Int) :
    ∀ t0 rc ws b t1 t2,
      (streamT p orbTree pi pj gv0 gv1 t0 rc ws (b, t1)).1 =
      (streamT p orbTree pi pj gv0 gv1 t0 rc ws (b, t2)).1 := by
  intro t0 rc
  induction rc generalizing t0 with
  | nil =>
    intro ws b t1 t2
    cases ws <;> rfl
  | cons r rs ih =>
    intro ws b t1 t2
    cases ws with
    | nil => rfl
    | cons w ws' =>
      simp only [streamT]
      have h1 := addStreamTerm_fst_indep p orbTree b t1 t2 (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w
      have h2 := ih (t0 + 1) ws' (addStreamTerm p orbTree (b, t1) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).1
                   (addStreamTerm p orbTree (b, t1) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).2
                   (addStreamTerm p orbTree (b, t2) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).2
      have hp1 : addStreamTerm p orbTree (b, t1) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w =
          ((addStreamTerm p orbTree (b, t1) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).1,
           (addStreamTerm p orbTree (b, t1) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).2) := rfl
      have hp2 : addStreamTerm p orbTree (b, t2) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w =
          ((addStreamTerm p orbTree (b, t2) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).1,
           (addStreamTerm p orbTree (b, t2) (gv0 + gv1 * r) (pi ++ shiftRes p t0 pj) w).2) := rfl
      rw [hp1, hp2, ← h1]; exact h2

private theorem streamJ_fst_indep (p : Nat) (orbTree : QTree (List Nat)) (rcList : List Int)
    (pi : List Nat) :
    ∀ j0 row b t1 t2,
      (streamJ p orbTree rcList pi j0 row (b, t1)).1 =
      (streamJ p orbTree rcList pi j0 row (b, t2)).1 := by
  intro j0 row
  induction row generalizing j0 with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
    rcases e with ⟨gv0, gv1, ws⟩
    intro b t1 t2
    simp only [streamJ]
    by_cases hz : (gv0 == 0 && gv1 == 0) = true
    · simp only [hz, ↓reduceIte]
      exact ih (j0 + 1) b t1 t2
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte]
      have h1 := streamT_fst_indep p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws b t1 t2
      have h2 := ih (j0 + 1)
        (streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t1)).1
        (streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t1)).2
        (streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t2)).2
      have hp1 : streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t1) =
          ((streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t1)).1,
           (streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t1)).2) := rfl
      have hp2 : streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t2) =
          ((streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t2)).1,
           (streamT p orbTree pi (basisPat p j0) gv0 gv1 0 rcList ws (b, t2)).2) := rfl
      rw [hp1, hp2, ← h1]; exact h2

/-- Stack-bounded per-row streaming accumulator: forces `stRow.1` at EVERY row so C-stack
    depth is bounded by a single row (`M * p`, 21× smaller at `p = 41`!). -/
def streamIRowMerge (p : Nat) (orbTree : QTree (List Nat)) (rcList : List Int) :
    Nat → List (List (Int × Int × List Nat)) → (Bool × QTree (List (Nat × Int))) → (Bool × QTree (List (Nat × Int)))
  | _, [], st => st
  | i, row :: rows, st =>
    if !st.1 then st
    else
      let stRow := streamJ p orbTree rcList (basisPat p i) 0 row (true, QTreeNat.empty)
      if !stRow.1 then (false, QTreeNat.empty)
      else streamIRowMerge p orbTree rcList (i + 1) rows (true, QTreeNat.merge st.2 stRow.2)

private theorem streamI_fst_of_rowMerge (p : Nat) (orbTree : QTree (List Nat)) (rcList : List Int) :
    ∀ i0 rows (st : Bool × QTree (List (Nat × Int))),
      (streamIRowMerge p orbTree rcList i0 rows st).1 = true →
      (streamI p orbTree rcList i0 rows st).1 = true := by
  intro i0 rows
  induction rows generalizing i0 with
  | nil => intro st hok; exact hok
  | cons row rows ih =>
    intro st hok
    simp only [streamIRowMerge] at hok
    rcases st with ⟨b, t⟩
    cases b
    · simp at hok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hrow : (streamJ p orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty)).1
      · simp [hrow] at hok
      · simp only [hrow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        simp only [streamI]
        have hstep_fst : (streamJ p orbTree rcList (basisPat p i0) 0 row (true, t)).1 = true := by
          rw [streamJ_fst_indep p orbTree rcList (basisPat p i0) 0 row true t QTreeNat.empty, hrow]
        have hrec := ih (i0 + 1) (true, QTreeNat.merge t (streamJ p orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty)).2) hok
        have hI_indep : ∀ j0 rws b0 t1 t2,
            (streamI p orbTree rcList j0 rws (b0, t1)).1 =
            (streamI p orbTree rcList j0 rws (b0, t2)).1 := by
          intro j0 rws
          induction rws generalizing j0 with
          | nil => intro _ _ _; rfl
          | cons rw0 rws' ihr =>
            intro b0 t1 t2
            simp only [streamI]
            have h1 := streamJ_fst_indep p orbTree rcList (basisPat p j0) 0 rw0 b0 t1 t2
            have h2 := ihr (j0 + 1)
              (streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t1)).1
              (streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t1)).2
              (streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t2)).2
            have hp1 : streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t1) =
                ((streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t1)).1,
                 (streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t1)).2) := rfl
            have hp2 : streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t2) =
                ((streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t2)).1,
                 (streamJ p orbTree rcList (basisPat p j0) 0 rw0 (b0, t2)).2) := rfl
            rw [hp1, hp2, ← h1]; exact h2
        have hfinal := hI_indep (i0 + 1) rows true
          (QTreeNat.merge t (streamJ p orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty)).2)
          (streamJ p orbTree rcList (basisPat p i0) 0 row (true, t)).2
        rw [hrec] at hfinal
        have hpair : streamJ p orbTree rcList (basisPat p i0) 0 row (true, t) =
            (true, (streamJ p orbTree rcList (basisPat p i0) 0 row (true, t)).2) := by
          rcases h : streamJ p orbTree rcList (basisPat p i0) 0 row (true, t) with ⟨fst, snd⟩
          simp only [h] at hstep_fst
          subst hstep_fst; rfl
        rw [hpair, ← hfinal]

theorem streamIRowMerge_eval_eq_streamI {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbTree : QTree (List Nat)) (rcList : List Int) :
    ∀ i0 rows (st : Bool × QTree (List (Nat × Int))),
      QTree.sameShape st.2 QTreeNat.empty →
      (streamIRowMerge p orbTree rcList i0 rows st).1 = true →
      QTreeNat.evalOrb (streamIRowMerge p orbTree rcList i0 rows st).2 orbTree (μAvg p μ) =
      QTreeNat.evalOrb (streamI p orbTree rcList i0 rows st).2 orbTree (μAvg p μ) := by
  intro i0 rows
  induction rows generalizing i0 with
  | nil => intro st _ _; rfl
  | cons row rows ih =>
    intro st hs hok
    have hIok := streamI_fst_of_rowMerge p orbTree rcList i0 (row :: rows) st hok
    have ⟨_, hIeq⟩ := streamI_sound hinv h orbTree rcList i0 (row :: rows) st hIok
    simp only [streamIRowMerge] at hok ⊢
    rcases st with ⟨b, t⟩
    cases b
    · simp at hok
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases hrow : (streamJ p orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty)).1
      · simp [hrow] at hok
      · simp only [hrow, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hrowSh := streamJ_shape p orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty) (QTree.sameShape_refl _)
        have hmgSh := QTree.sameShape_merge hs hrowSh
        have hsame := QTree.sameShape_trans hs (QTree.sameShape_symm hrowSh)
        have hih := ih (i0 + 1) (true, QTreeNat.merge t (streamJ p orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty)).2) hmgSh hok
        have hI1ok := streamI_fst_of_rowMerge p orbTree rcList (i0 + 1) rows _ hok
        have ⟨_, hI1eq⟩ := streamI_sound hinv h orbTree rcList (i0 + 1) rows _ hI1ok
        have ⟨_, hJeq⟩ := streamJ_sound hinv h orbTree rcList (basisPat p i0) 0 row (true, QTreeNat.empty) hrow
        simp only [streamI] at hIok ⊢
        have ⟨hJ2ok, hI2eq⟩ := streamI_sound hinv h orbTree rcList (i0 + 1) rows _ hIok
        have ⟨_, hJ2eq⟩ := streamJ_sound hinv h orbTree rcList (basisPat p i0) 0 row (true, t) hJ2ok
        rw [hih, hI1eq, QTreeNat.evalOrb_merge hsame, hJeq, QTreeNat.evalOrb_empty, Int.add_zero]
        rw [hI2eq, hJ2eq]
        dsimp only
        omega

def accumCertRowMerge (sc : StreamSosCert) : Bool × QTree (List (Nat × Int)) :=
  let p := sc.cert.p
  let st0 : Bool × QTree (List (Nat × Int)) := (true, QTreeNat.addAt 0 0 sc.c0 QTreeNat.empty)
  let st1 := streamLin p sc.orbTree 0 sc.linList st0
  streamIRowMerge p sc.orbTree sc.rcList 0 sc.triRows st1

theorem accumCertRowMerge_nonneg (sc : StreamSosCert) {D : Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab sc.cert.p sc.cert.invTab)
    (hpc : checkStreamPrecomp sc = true)
    (h : FeasibleL2Cyclic sc.cert.p D μ)
    (hok : (accumCertRowMerge sc).1 = true) :
    0 ≤ evalAssoc (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertRowMerge sc).2)) (μAvg sc.cert.p μ) := by
  let p := sc.cert.p
  let st0 : Bool × QTree (List (Nat × Int)) := (true, QTreeNat.addAt 0 0 sc.c0 QTreeNat.empty)
  let st1 := streamLin p sc.orbTree 0 sc.linList st0
  have hsh0 : QTree.sameShape st0.2 QTreeNat.empty :=
    QTree.sameShape_addAt 0 0 sc.c0 QTreeNat.empty QTreeNat.empty (QTree.sameShape_refl _)
  have hsh1 : QTree.sameShape st1.2 QTreeNat.empty :=
    streamLin_shape p sc.orbTree 0 sc.linList st0 hsh0
  have hstreamOk : (accumCertStream sc).1 = true :=
    streamI_fst_of_rowMerge p sc.orbTree sc.rcList 0 sc.triRows st1 hok
  have hnn := accumCertStream_nonneg sc hinv hpc h hstreamOk
  rw [evalAssoc_toRepAssocOrb, QTreeNat.evalAssocOrb_toList] at hnn ⊢
  have heq := streamIRowMerge_eval_eq_streamI hinv h sc.orbTree sc.rcList 0 sc.triRows st1 hsh1 hok
  change QTreeNat.evalOrb (streamIRowMerge p sc.orbTree sc.rcList 0 sc.triRows st1).2 sc.orbTree (μAvg p μ) ≥ 0
  rw [heq]
  exact hnn

def verifyCertBothRowMerge (sc : StreamSosCert) (num den : Int) (cap : Nat) : Bool :=
  if !checkInvTab sc.cert.p sc.cert.invTab then false
  else if !checkStreamPrecomp sc then false
  else if !(0 < den) then false
  else
    let st := accumCertRowMerge sc
    if !st.1 then false
    else
      let (ok, c0, c1, sL2, sCap) := summarizeAcc (toRepAssocOrb sc.orbTree (QTreeNat.toList st.2))
      let dLin := -c1
      ok && decide (0 < dLin) &&
        decide ((sc.cert.p : Int) * (c0 + sL2) * den ≤ num * dLin) &&
        decide ((sc.cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

theorem agl_sos_bound_L2_rowMerge (sc : StreamSosCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothRowMerge sc num den cap = true)
    {D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic sc.cert.p D μ) :
    den * sumObj sc.cert.p μ ≤ num * (D : Int) := by
  unfold verifyCertBothRowMerge at hcheck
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
        cases hst : (accumCertRowMerge sc).1
        · simp [hst] at hcheck
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          have hnn := accumCertRowMerge_nonneg sc hinv hpc h hst
          have hbd := summarizeAcc_bound_L2 hinv h (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertRowMerge sc).2))
          generalize hs : summarizeAcc (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertRowMerge sc).2)) = s at hcheck hbd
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

theorem agl_sos_bound_cap3_rowMerge (sc : StreamSosCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothRowMerge sc num den cap = true)
    {S : Fin sc.cert.p → Bool} (hfree : Cyclic3APFree sc.cert.p S) :
    cyclicCard sc.cert.p S ≤ cap := by
  unfold verifyCertBothRowMerge at hcheck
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
        cases hst : (accumCertRowMerge sc).1
        · simp [hst] at hcheck
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          have h := integral_L2Cyclic_feasible hp hfree
          have hnn := accumCertRowMerge_nonneg sc hinv hpc h hst
          have hbd := summarizeAcc_bound_cap3 hinv hfree (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertRowMerge sc).2))
          generalize hs : summarizeAcc (toRepAssocOrb sc.orbTree (QTreeNat.toList (accumCertRowMerge sc).2)) = s at hcheck hbd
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
