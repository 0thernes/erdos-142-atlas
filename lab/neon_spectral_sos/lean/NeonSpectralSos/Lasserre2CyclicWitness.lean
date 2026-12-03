import NeonSpectralSos.Lasserre2CyclicCore
import NeonSpectralSos.Lasserre2CyclicFast
import NeonSpectralSos.Lasserre2CyclicTree

/-!
# O(1) Witness-Guided Pure-Kernel Verifier for Large Prime `L_2(ℤ_p)` SoS Certificates

Eliminates the `O(|L|^2)` `canonOrbWithWitness` search inside the Lean kernel for
`p ∈ {23, 29, 31, 37, 41}` by checking ONE packed `Nat` witness per `(i, j, t)` in O(1):
- Even code `2 * (a * p + d)` => verifies `HasCyclic3AP p U` in 6 comparisons;
- Odd code  `2 * ((id * p + a) * p + s) + 1` => verifies `1 ≤ a < p ∧ sameRes p (affMap p a s U) orbReps[id]!`
  in O(1) and accumulates into a depth-3 `QTree` keyed by `id : Nat`!

Zero `native_decide`, zero `Classical.choice`, zero axioms (`[]`)!
-/

namespace NeonSpectralSos

/-! ### 1. O(1) Decidable Residue-Set Equivalence and 3-AP Witness Checkers -/

def memModBool (p r : Nat) (U : List Nat) : Bool :=
  U.any (fun x => x % p == r % p)

private theorem memMod_of_bool {p r : Nat} {U : List Nat} (h : memModBool p r U = true) :
    memMod p (r % p) U := by
  unfold memModBool at h
  simp only [List.any_eq_true, beq_iff_eq] at h
  exact h

def sameResBool (p : Nat) (U V : List Nat) : Bool :=
  U.all (fun x => memModBool p x V) && V.all (fun y => memModBool p y U)

theorem sameRes_of_bool {p : Nat} {U V : List Nat} (h : sameResBool p U V = true) :
    sameRes p U V := by
  unfold sameResBool at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro r _
  constructor
  · rintro ⟨x, hx, hxr⟩
    have hm := memMod_of_bool (h.1 x hx)
    rw [hxr] at hm
    exact hm
  · rintro ⟨y, hy, hyr⟩
    have hm := memMod_of_bool (h.2 y hy)
    rw [hyr] at hm
    exact hm

def checkApWit (p a d : Nat) (U : List Nat) : Bool :=
  decide (a < p) && decide (0 < d) && decide (d < p) &&
  memModBool p a U &&
  memModBool p ((a + d) % p) U &&
  memModBool p ((a + 2 * d) % p) U

theorem hasCyclic3AP_of_wit {p a d : Nat} {U : List Nat} (h : checkApWit p a d U = true) :
    HasCyclic3AP p U := by
  unfold checkApWit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hd0⟩, hdp⟩, h0⟩, h1⟩, h2⟩ := h
  have hp0 : 0 < p := by omega
  have m0 := memMod_of_bool h0
  rw [Nat.mod_eq_of_lt ha] at m0
  have m1 := memMod_of_bool h1
  rw [Nat.mod_mod] at m1
  have m2 := memMod_of_bool h2
  rw [Nat.mod_mod] at m2
  exact ⟨a, d, ha, hd0, hdp, m0, m1, m2⟩

/-! ### 2. `Nat`-Keyed Depth-3 `QTree` (Integer Orbit-ID Keys, Zero `List Nat` Equality!) -/

def evalAssocNat (acc : List (Nat × Int)) (orbReps : Array (List Nat)) (ν : List Nat → Int) : Int :=
  listSumInt (acc.map (fun kv => kv.2 * ν orbReps[kv.1]!))

def addAssocNat (k : Nat) (v : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + v) :: rest
    else (k', v') :: addAssocNat k v rest

theorem evalAssocNat_addAssocNat (k : Nat) (v : Int) (acc : List (Nat × Int))
    (orbReps : Array (List Nat)) (ν : List Nat → Int) :
    evalAssocNat (addAssocNat k v acc) orbReps ν = v * ν orbReps[k]! + evalAssocNat acc orbReps ν := by
  induction acc with
  | nil =>
    unfold addAssocNat evalAssocNat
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
      simp only [↓reduceIte, evalAssocNat, List.map_cons, listSumInt, Int.add_mul]
      omega
    · have hkf : (k == k') = false := by
        cases h0 : (k == k')
        · rfl
        · exact False.elim (hk h0)
      rw [hkf]
      simp only [Bool.false_eq_true, ↓reduceIte, evalAssocNat, List.map_cons, listSumInt]
      unfold evalAssocNat at ih
      rw [ih]; omega

def QTreeNat.empty : QTree (List (Nat × Int)) :=
  let e0 := QTree.leaf []
  let e1 := QTree.node e0 e0 e0 e0
  let e2 := QTree.node e1 e1 e1 e1
  QTree.node e2 e2 e2 e2

def QTreeNat.eval (t : QTree (List (Nat × Int))) (orbReps : Array (List Nat)) (ν : List Nat → Int) : Int :=
  match t with
  | .leaf acc => evalAssocNat acc orbReps ν
  | .node a b c d =>
    QTreeNat.eval a orbReps ν + QTreeNat.eval b orbReps ν +
    QTreeNat.eval c orbReps ν + QTreeNat.eval d orbReps ν

def QTreeNat.toList (t : QTree (List (Nat × Int))) : List (Nat × Int) :=
  match t with
  | .leaf acc => acc
  | .node a b c d => QTreeNat.toList a ++ QTreeNat.toList b ++ QTreeNat.toList c ++ QTreeNat.toList d

theorem QTreeNat.eval_empty (orbReps : Array (List Nat)) (ν : List Nat → Int) :
    QTreeNat.eval QTreeNat.empty orbReps ν = 0 := rfl

theorem QTreeNat.evalAssocNat_toList (t : QTree (List (Nat × Int)))
    (orbReps : Array (List Nat)) (ν : List Nat → Int) :
    evalAssocNat (QTreeNat.toList t) orbReps ν = QTreeNat.eval t orbReps ν := by
  induction t with
  | leaf acc => rfl
  | node a b c d iha ihb ihc ihd =>
    simp only [QTreeNat.toList, QTreeNat.eval]
    unfold evalAssocNat at iha ihb ihc ihd ⊢
    simp only [List.map_append, listSumInt_append]
    rw [iha, ihb, ihc, ihd]

def QTreeNat.addAt (idx k : Nat) (v : Int) :
    QTree (List (Nat × Int)) → QTree (List (Nat × Int))
  | .leaf acc => .leaf (addAssocNat k v acc)
  | .node a b c d =>
    match idx % 4 with
    | 0 => .node (QTreeNat.addAt (idx / 4) k v a) b c d
    | 1 => .node a (QTreeNat.addAt (idx / 4) k v b) c d
    | 2 => .node a b (QTreeNat.addAt (idx / 4) k v c) d
    | _ => .node a b c (QTreeNat.addAt (idx / 4) k v d)

theorem QTreeNat.eval_addAt (idx k : Nat) (v : Int) (t : QTree (List (Nat × Int)))
    (orbReps : Array (List Nat)) (ν : List Nat → Int) :
    QTreeNat.eval (QTreeNat.addAt idx k v t) orbReps ν =
      v * ν orbReps[k]! + QTreeNat.eval t orbReps ν := by
  induction t generalizing idx with
  | leaf acc =>
    simp only [QTreeNat.addAt, QTreeNat.eval]
    exact evalAssocNat_addAssocNat k v acc orbReps ν
  | node a b c d iha ihb ihc ihd =>
    simp only [QTreeNat.addAt]
    cases idx % 4 with
    | zero => simp only [QTreeNat.eval, iha]; omega
    | succ m =>
      cases m with
      | zero => simp only [QTreeNat.eval, ihb]; omega
      | succ m2 =>
        cases m2 with
        | zero => simp only [QTreeNat.eval, ihc]; omega
        | succ _ => simp only [QTreeNat.eval, ihd]; omega

/-! ### 3. O(1) Packed Witness Verifier and Accumulator -/

/-- State is `(ok, tree)`: if any witness fails to verify, `ok` becomes `false`. -/
def addWitTerm (p : Nat) (orbReps : Array (List Nat))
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
      if decide (1 ≤ a) && decide (a < p) && decide (id < orbReps.size) &&
         sameResBool p (affMap p a s U) orbReps[id]! then
        (true, QTreeNat.addAt id id coeff st.2)
      else (false, st.2)

theorem addWitTerm_sound {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (orbReps : Array (List Nat))
    (st : Bool × QTree (List (Nat × Int)))
    (coeff : Int) (U : List Nat) (code : Nat) :
    let st' := addWitTerm p orbReps st coeff U code
    st'.1 = true →
    st.1 = true ∧ QTreeNat.eval st'.2 orbReps (μAvg p μ) =
      coeff * μAvg p μ U + QTreeNat.eval st.2 orbReps (μAvg p μ) := by
  have havg := μAvg_feasible hinv h
  unfold addWitTerm
  cases hst : st.1
  · simp only [Bool.not_false, ↓reduceIte]
    intro hfalse; exact Bool.noConfusion (hst ▸ hfalse)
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
                      decide (code / 2 / p / p < orbReps.size) &&
                      sameResBool p (affMap p (code / 2 / p % p) (code / 2 % p) U) orbReps[code / 2 / p / p]!)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hf; exact False.elim hf
        · simp only [↓reduceIte]
          intro _
          refine ⟨trivial, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨⟨⟨ha1, hap⟩, _⟩, hsameb⟩ := hchk
          have heq : μAvg p μ U = μAvg p μ orbReps[code / 2 / p / p]! := by
            rw [← μAvg_aff_invariant hinv h (code / 2 / p % p) (code / 2 % p) ha1 hap U]
            exact havg.set_inv _ _ (sameRes_of_bool hsameb)
          rw [QTreeNat.eval_addAt, heq]

def foldNatW (n : Nat) (st : Bool × QTree (List (Nat × Int)))
    (step : (Bool × QTree (List (Nat × Int))) → Nat → (Bool × QTree (List (Nat × Int)))) :
    Bool × QTree (List (Nat × Int)) :=
  match n with
  | 0 => st
  | k + 1 => step (foldNatW k st step) k

theorem foldNatW_sound (n : Nat) (st : Bool × QTree (List (Nat × Int)))
    (step : (Bool × QTree (List (Nat × Int))) → Nat → (Bool × QTree (List (Nat × Int))))
    (f : Nat → Int) (orbReps : Array (List Nat)) (ν : List Nat → Int)
    (hstep : ∀ s i, i < n → (step s i).1 = true →
      s.1 = true ∧ QTreeNat.eval (step s i).2 orbReps ν = f i + QTreeNat.eval s.2 orbReps ν) :
    (foldNatW n st step).1 = true →
    st.1 = true ∧ QTreeNat.eval (foldNatW n st step).2 orbReps ν =
      sumNat n f + QTreeNat.eval st.2 orbReps ν := by
  induction n with
  | zero =>
    intro hok; simp [foldNatW, sumNat]; exact hok
  | succ k ih =>
    intro hok
    simp only [foldNatW] at hok ⊢
    have ⟨hok_k, heq_k⟩ := hstep (foldNatW k st step) k (Nat.lt_succ_self k) hok
    have ⟨hok_0, heq_0⟩ := ih (fun s i hi => hstep s i (Nat.lt_succ_of_lt hi)) hok_k
    refine ⟨hok_0, ?_⟩
    rw [heq_k, heq_0, sumNat_succ]
    omega

/-! ### 4. Witness-Guided `PrecompWitCert` with Direct O(1) Verification -/

structure PrecompWitCert where
  pc : PrecompSosCert
  orbReps : Array (List Nat) -- orbReps[0] = [], orbReps[1] = [0], others len <= 4
  linWits : Array Nat        -- length M
  triWits : Array Nat        -- length M * M * p, indexed by (i * M + j) * p + t

def accumCertWit (pw : PrecompWitCert) : Bool × QTree (List (Nat × Int)) :=
  let p := pw.pc.cert.p
  let M := (p - 1) / 2 + 1
  let st0 : Bool × QTree (List (Nat × Int)) :=
    if decide (0 < pw.orbReps.size) && pw.orbReps[0]!.isEmpty then
      (true, QTreeNat.addAt 0 0 pw.pc.c0 QTreeNat.empty)
    else (false, QTreeNat.empty)
  let st1 := foldNatW M st0 (fun s i =>
    addWitTerm p pw.orbReps s pw.pc.lin0[i]! (basisPat p i) pw.linWits[i]!)
  foldNatW M st1 (fun sA i =>
    let pi := basisPat p i
    foldNatW M sA (fun sB j =>
      let idx := i * M + j
      let gv0 := pw.pc.g0[idx]!
      let gv1 := pw.pc.g1[idx]!
      if gv0 == 0 && gv1 == 0 then sB
      else
        let pj := basisPat p j
        let base := idx * p
        foldNatW p sB (fun sC t =>
          addWitTerm p pw.orbReps sC (gv0 + gv1 * pw.pc.rc[t]!) (pi ++ shiftRes p t pj) pw.triWits[base + t]!)))

def toRepAssoc (orbReps : Array (List Nat)) (L : List (Nat × Int)) : List (List Nat × Int) :=
  L.map (fun kv => (orbReps[kv.1]!, kv.2))

theorem evalAssoc_toRepAssoc (orbReps : Array (List Nat)) (L : List (Nat × Int)) (ν : List Nat → Int) :
    evalAssoc (toRepAssoc orbReps L) ν = evalAssocNat L orbReps ν := by
  unfold evalAssoc evalAssocNat toRepAssoc
  rw [List.map_map]
  rfl

theorem accumCertWit_nonneg {D : Nat} {μ : List Nat → Int}
    (pw : PrecompWitCert)
    (hinv : ValidInvTab pw.pc.cert.p pw.pc.cert.invTab)
    (hpc : checkPrecomp pw.pc = true)
    (h : FeasibleL2Cyclic pw.pc.cert.p D μ)
    (hok : (accumCertWit pw).1 = true) :
    0 ≤ evalAssoc (toRepAssoc pw.orbReps (QTreeNat.toList (accumCertWit pw).2)) (μAvg pw.pc.cert.p μ) := by
  rw [evalAssoc_toRepAssoc, QTreeNat.evalAssocNat_toList]
  have htree_nn := eval_accumCertTree_nonneg pw.pc hinv hpc h
  let p := pw.pc.cert.p
  let M := (p - 1) / 2 + 1
  -- Expand `(accumCertWit pw)` using `foldNatW_sound` and match `accumCertTree` term-for-term!
  have htree_eq : (accumCertTree pw.pc).eval (μAvg p μ) =
      pw.pc.c0 * μAvg p μ [] +
      sumNat M (fun i => pw.pc.lin0[i]! * μAvg p μ (basisPat p i)) +
      sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
        (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
          μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    unfold accumCertTree
    dsimp only
    rw [eval_foldNatT M _ _
          (fun i => sumNat M (fun j => sumNat p (fun t =>
            (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j)))))
          (μAvg p μ)
          (fun a1 i _ =>
            eval_foldNatT M a1 _
              (fun j => sumNat p (fun t =>
                (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
                  μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))
              (μAvg p μ)
              (fun a2 j _ => by
                by_cases hz : ((pw.pc.g0[i * M + j]! == 0) && (pw.pc.g1[i * M + j]! == 0)) = true
                · rw [hz]; simp only [↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hsum0 : sumNat p (fun t =>
                      (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
                        μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))) = 0 := by
                    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
                        sumNat_const, Int.mul_zero]
                  rw [hsum0, Int.zero_add]
                · have hzf : ((pw.pc.g0[i * M + j]! == 0) && (pw.pc.g1[i * M + j]! == 0)) = false := by
                    cases h' : ((pw.pc.g0[i * M + j]! == 0) && (pw.pc.g1[i * M + j]! == 0))
                    · rfl
                    · exact False.elim (hz h')
                  rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact eval_foldNatT p a2 _ _ (μAvg p μ)
                    (fun a3 t _ => eval_addTreeTerm hinv h a3 _ _)))]
    rw [eval_foldNatT M _ _
          (fun i => pw.pc.lin0[i]! * μAvg p μ (basisPat p i))
          (μAvg p μ)
          (fun a i _ => eval_addTreeTerm hinv h a _ _)]
    rw [eval_addTreeTerm hinv h QTree.empty _ _, QTree.eval_empty, Int.add_zero]
    dsimp only [p, M]
    omega
  unfold accumCertWit at hok ⊢
  dsimp only at hok ⊢
  have ⟨hok1, heq2⟩ := foldNatW_sound M _ _
    (fun i => sumNat M (fun j => sumNat p (fun t =>
      (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
        μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j)))))
    pw.orbReps (μAvg p μ)
    (fun sA i _ =>
      foldNatW_sound M sA _
        (fun j => sumNat p (fun t =>
          (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
            μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))
        pw.orbReps (μAvg p μ)
        (fun sB j _ => by
          by_cases hz : ((pw.pc.g0[i * ((pw.pc.cert.p - 1) / 2 + 1) + j]! == 0) &&
                         (pw.pc.g1[i * ((pw.pc.cert.p - 1) / 2 + 1) + j]! == 0)) = true
          · simp only [hz, ↓reduceIte]
            intro hokB
            refine ⟨hokB, ?_⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hz
            have hsum0 : sumNat p (fun t =>
                (pw.pc.g0[i * M + j]! + pw.pc.g1[i * M + j]! * pw.pc.rc[t]!) *
                  μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))) = 0 := by
              dsimp only [p, M]
              rw [sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
                  sumNat_const, Int.mul_zero]
            rw [hsum0, Int.zero_add]
          · simp only [hz]
            exact foldNatW_sound p sB _ _ pw.orbReps (μAvg p μ)
              (fun sC t _ => addWitTerm_sound hinv h pw.orbReps sC _ _ _)))
    hok
  have ⟨hok0, heq1⟩ := foldNatW_sound M _ _
    (fun i => pw.pc.lin0[i]! * μAvg p μ (basisPat p i))
    pw.orbReps (μAvg p μ)
    (fun s i _ => addWitTerm_sound hinv h pw.orbReps s _ _ _)
    hok1
  have heq0 : QTreeNat.eval (if decide (0 < pw.orbReps.size) && pw.orbReps[0]!.isEmpty then
        (true, QTreeNat.addAt 0 0 pw.pc.c0 QTreeNat.empty) else (false, QTreeNat.empty)).2
        pw.orbReps (μAvg p μ) = pw.pc.c0 * μAvg p μ [] := by
    cases h0 : (decide (0 < pw.orbReps.size) && pw.orbReps[0]!.isEmpty)
    · rw [h0] at hok0; simp at hok0
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      have hnil : pw.orbReps[0]! = [] := List.isEmpty_iff.mp h0.2
      rw [QTreeNat.eval_addAt, QTreeNat.eval_empty, hnil, Int.add_zero]
  rw [heq2, heq1, heq0]
  dsimp only [p, M] at htree_nn htree_eq ⊢
  omega

def verifyCertBothWit (pw : PrecompWitCert) (num den : Int) (cap : Nat) : Bool :=
  if !checkInvTab pw.pc.cert.p pw.pc.cert.invTab then false
  else if !checkPrecomp pw.pc then false
  else if !(0 < den) then false
  else
    let st := accumCertWit pw
    if !st.1 then false
    else
      let (ok, c0, c1, sL2, sCap) := summarizeAcc (toRepAssoc pw.orbReps (QTreeNat.toList st.2))
      let dLin := -c1
      ok && decide (0 < dLin) &&
        decide ((pw.pc.cert.p : Int) * (c0 + sL2) * den ≤ num * dLin) &&
        decide ((pw.pc.cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

theorem agl_sos_bound_L2_wit (pw : PrecompWitCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothWit pw num den cap = true)
    {D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic pw.pc.cert.p D μ) :
    den * sumObj pw.pc.cert.p μ ≤ num * (D : Int) := by
  unfold verifyCertBothWit at hcheck
  cases hinvb : checkInvTab pw.pc.cert.p pw.pc.cert.invTab
  · simp [hinvb] at hcheck
  · simp only [hinvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hpc : checkPrecomp pw.pc
    · simp [hpc] at hcheck
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hinv := validInvTab_of_check hinvb
      have hp : 3 ≤ pw.pc.cert.p := hinv.1
      by_cases hden : (0 < den)
      · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hst : (accumCertWit pw).1
        · simp [hst] at hcheck
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          have hnn := accumCertWit_nonneg pw hinv hpc h hst
          have hbd := summarizeAcc_bound_L2 hinv h (toRepAssoc pw.orbReps (QTreeNat.toList (accumCertWit pw).2))
          generalize hs : summarizeAcc (toRepAssoc pw.orbReps (QTreeNat.toList (accumCertWit pw).2)) = s at hcheck hbd
          rcases s with ⟨ok, c0, c1, sL2, sCap⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hok, hdLin⟩, hineq⟩, _⟩ := hcheck
          have hbd' := hbd hok
          have hcomb : 0 ≤ (c0 + sL2) * ((pw.pc.cert.p * (pw.pc.cert.p - 1) * D : Nat) : Int) +
                           c1 * (((pw.pc.cert.p - 1 : Nat) : Int) * sumObj pw.pc.cert.p μ) := Int.le_trans hnn hbd'
          have hp1 : (0 : Int) < ((pw.pc.cert.p - 1 : Nat) : Int) := by omega
          have hfac : ((pw.pc.cert.p - 1 : Nat) : Int) * ((-c1) * sumObj pw.pc.cert.p μ) ≤
                      ((pw.pc.cert.p - 1 : Nat) : Int) * ((pw.pc.cert.p : Int) * (c0 + sL2) * (D : Int)) := by
            have eL : ((pw.pc.cert.p - 1 : Nat) : Int) * ((-c1) * sumObj pw.pc.cert.p μ) =
                      -(c1 * (((pw.pc.cert.p - 1 : Nat) : Int) * sumObj pw.pc.cert.p μ)) := by
              rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
            have eR : ((pw.pc.cert.p - 1 : Nat) : Int) * ((pw.pc.cert.p : Int) * (c0 + sL2) * (D : Int)) =
                      (c0 + sL2) * ((pw.pc.cert.p * (pw.pc.cert.p - 1) * D : Nat) : Int) := by
              push_cast; ac_rfl
            rw [eL, eR]; omega
          have hcore : (-c1) * sumObj pw.pc.cert.p μ ≤ (pw.pc.cert.p : Int) * (c0 + sL2) * (D : Int) :=
            int_le_of_mul_pos_left hp1 hfac
          have h1 := Int.mul_le_mul_of_nonneg_left hcore (by omega : 0 ≤ den)
          have h2 := Int.mul_le_mul_of_nonneg_right hineq (Int.natCast_nonneg D)
          have h3 : (-c1) * (den * sumObj pw.pc.cert.p μ) ≤ (-c1) * (num * (D : Int)) := by
            have eA : (-c1) * (den * sumObj pw.pc.cert.p μ) = den * ((-c1) * sumObj pw.pc.cert.p μ) := by ac_rfl
            have eB : den * ((pw.pc.cert.p : Int) * (c0 + sL2) * (D : Int)) =
                      (pw.pc.cert.p : Int) * (c0 + sL2) * den * (D : Int) := by ac_rfl
            have eC : (-c1) * (num * (D : Int)) = num * (-c1) * (D : Int) := by ac_rfl
            rw [eA, eC]; rw [eB] at h1; exact Int.le_trans h1 h2
          exact int_le_of_mul_pos_left hdLin h3
      · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
        exact Bool.noConfusion hcheck

theorem agl_sos_bound_cap3_wit (pw : PrecompWitCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothWit pw num den cap = true)
    {S : Fin pw.pc.cert.p → Bool} (hfree : Cyclic3APFree pw.pc.cert.p S) :
    cyclicCard pw.pc.cert.p S ≤ cap := by
  unfold verifyCertBothWit at hcheck
  cases hinvb : checkInvTab pw.pc.cert.p pw.pc.cert.invTab
  · simp [hinvb] at hcheck
  · simp only [hinvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hpc : checkPrecomp pw.pc
    · simp [hpc] at hcheck
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hinv := validInvTab_of_check hinvb
      have hp : 3 ≤ pw.pc.cert.p := hinv.1
      by_cases hden : (0 < den)
      · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hst : (accumCertWit pw).1
        · simp [hst] at hcheck
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          have h := integral_L2Cyclic_feasible hp hfree
          have hnn := accumCertWit_nonneg pw hinv hpc h hst
          have hbd := summarizeAcc_bound_cap3 hinv hfree (toRepAssoc pw.orbReps (QTreeNat.toList (accumCertWit pw).2))
          generalize hs : summarizeAcc (toRepAssoc pw.orbReps (QTreeNat.toList (accumCertWit pw).2)) = s at hcheck hbd
          rcases s with ⟨ok, c0, c1, sL2, sCap⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨_, hdLin⟩, _⟩, hineq⟩ := hcheck
          have hcomb : 0 ≤ (c0 + sCap) * ((pw.pc.cert.p * (pw.pc.cert.p - 1) : Nat) : Int) +
                           c1 * (((pw.pc.cert.p - 1 : Nat) : Int) * (cyclicCard pw.pc.cert.p S : Int)) :=
            Int.le_trans hnn hbd
          have hp1 : (0 : Int) < ((pw.pc.cert.p - 1 : Nat) : Int) := by omega
          have hfac : ((pw.pc.cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard pw.pc.cert.p S : Int)) ≤
                      ((pw.pc.cert.p - 1 : Nat) : Int) * ((pw.pc.cert.p : Int) * (c0 + sCap)) := by
            have eL : ((pw.pc.cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard pw.pc.cert.p S : Int)) =
                      -(c1 * (((pw.pc.cert.p - 1 : Nat) : Int) * (cyclicCard pw.pc.cert.p S : Int))) := by
              rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
            have eR : ((pw.pc.cert.p - 1 : Nat) : Int) * ((pw.pc.cert.p : Int) * (c0 + sCap)) =
                      (c0 + sCap) * ((pw.pc.cert.p * (pw.pc.cert.p - 1) : Nat) : Int) := by
              push_cast; ac_rfl
            rw [eL, eR]; omega
          have hcore : (-c1) * (cyclicCard pw.pc.cert.p S : Int) ≤ (pw.pc.cert.p : Int) * (c0 + sCap) :=
            int_le_of_mul_pos_left hp1 hfac
          have hlt : (-c1) * (cyclicCard pw.pc.cert.p S : Int) < (-c1) * ((cap + 1 : Nat) : Int) := by
            have eR : (-c1) * ((cap + 1 : Nat) : Int) = ((cap + 1 : Nat) : Int) * (-c1) := by ac_rfl
            rw [eR]; exact Int.lt_of_le_of_lt hcore hineq
          have hlt_int : (cyclicCard pw.pc.cert.p S : Int) < ((cap + 1 : Nat) : Int) :=
            int_lt_of_mul_pos_left hdLin hlt
          omega
      · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
        exact Bool.noConfusion hcheck

end NeonSpectralSos
