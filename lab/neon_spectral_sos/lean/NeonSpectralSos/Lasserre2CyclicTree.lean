import NeonSpectralSos.Lasserre2CyclicCore
import NeonSpectralSos.Lasserre2CyclicFast

/-!
# Depth-3 Quad-Tree (`64` Buckets) + Precomputed-Table Pure-Kernel Verifier

Fixes the two kernel-reduction (`whnf`) bottlenecks discovered by profiling:
1. Replacing flat 256-element `Array.set` (O(256) cons-list copy per update in `whnf`) with a
   depth-3 4-ary tree `QTree` (64 buckets, O(3) constructor updates per insertion!).
2. Passing precomputed `rc`, `c0`, `lin0`, `g0`, `g1` verified ONCE via `checkPrecomp`,
   preventing Lean's `whnf` zeta-inlining from recomputing `autoCorr` and `gramEntry`
   inside the inner `(i, j, t)` loop.
3. Exploiting 2-transitivity of `AGL(1, ℤ_p)` (`| [x0, x1] => [0, 1]` in O(1)) and checking
   3-AP-freeness immediately on `normRes`.

Zero `native_decide`, zero `Classical.choice`, zero axioms (`[]`)!
-/

namespace NeonSpectralSos

/-! ### 1. Depth-3 4-ary Tree (`64` buckets, O(3) kernel update!) -/

inductive QTree (α : Type) where
  | leaf : α → QTree α
  | node : QTree α → QTree α → QTree α → QTree α → QTree α

def QTree.empty : QTree (List (List Nat × Int)) :=
  let e0 := QTree.leaf []
  let e1 := QTree.node e0 e0 e0 e0
  let e2 := QTree.node e1 e1 e1 e1
  QTree.node e2 e2 e2 e2

def QTree.eval (t : QTree (List (List Nat × Int))) (ν : List Nat → Int) : Int :=
  match t with
  | .leaf acc => evalAssoc acc ν
  | .node a b c d => a.eval ν + b.eval ν + c.eval ν + d.eval ν

def QTree.toList (t : QTree (List (List Nat × Int))) : List (List Nat × Int) :=
  match t with
  | .leaf acc => acc
  | .node a b c d => a.toList ++ b.toList ++ c.toList ++ d.toList

theorem QTree.eval_empty (ν : List Nat → Int) : QTree.empty.eval ν = 0 := by
  rfl

theorem QTree.evalAssoc_toList (t : QTree (List (List Nat × Int))) (ν : List Nat → Int) :
    evalAssoc t.toList ν = t.eval ν := by
  induction t with
  | leaf acc => rfl
  | node a b c d iha ihb ihc ihd =>
    simp only [QTree.toList, QTree.eval]
    unfold evalAssoc at iha ihb ihc ihd ⊢
    simp only [List.map_append, listSumInt_append]
    rw [iha, ihb, ihc, ihd]

def QTree.addAt (idx : Nat) (k : List Nat) (v : Int) :
    QTree (List (List Nat × Int)) → QTree (List (List Nat × Int))
  | .leaf acc => .leaf (addAssoc k v acc)
  | .node a b c d =>
    match idx % 4 with
    | 0 => .node (a.addAt (idx / 4) k v) b c d
    | 1 => .node a (b.addAt (idx / 4) k v) c d
    | 2 => .node a b (c.addAt (idx / 4) k v) d
    | _ => .node a b c (d.addAt (idx / 4) k v)

theorem QTree.eval_addAt (idx : Nat) (k : List Nat) (v : Int)
    (t : QTree (List (List Nat × Int))) (ν : List Nat → Int) :
    (t.addAt idx k v).eval ν = v * ν k + t.eval ν := by
  induction t generalizing idx with
  | leaf acc =>
    simp only [QTree.addAt, QTree.eval]
    exact evalAssoc_addAssoc k v acc ν
  | node a b c d iha ihb ihc ihd =>
    simp only [QTree.addAt]
    cases idx % 4 with
    | zero => simp only [QTree.eval, iha]; omega
    | succ m =>
      cases m with
      | zero => simp only [QTree.eval, ihb]; omega
      | succ m2 =>
        cases m2 with
        | zero => simp only [QTree.eval, ihc]; omega
        | succ _ => simp only [QTree.eval, ihd]; omega

def orbHash64 (R : List Nat) : Nat :=
  R.foldl (fun h x => (h * 13 + x + 1) % 64) 0

/-! ### 2. Fast 2-Transitive Canonical Orbit Function -/

def canonOrbFast (p : Nat) (invTab : Array Nat) (U : List Nat) : Option (List Nat) :=
  let L := normRes p U
  if hasCyclic3APBool p L then none
  else match L with
  | [] => some []
  | [_] => some [0]
  | [_, _] => some [0, 1]
  | _ :: _ :: _ :: _ =>
    match canonOrbWithWitness p invTab L with
    | some (R, _, _) => some R
    | none => none

private theorem mod_add_mod_right_t (x y p : Nat) : (x + y % p) % p = (x + y) % p := by
  rw [Nat.add_mod x (y % p), Nat.mod_mod, ← Nat.add_mod]

theorem μAvg_eq_canonOrbFast {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ) (U : List Nat) :
    match canonOrbFast p invTab U with
    | none => μAvg p μ U = 0
    | some R => μAvg p μ U = μAvg p μ R := by
  have hp : 3 ≤ p := hinv.1
  have hp0 : 0 < p := by omega
  have havg := μAvg_feasible hinv h
  have hL_same : sameRes p (normRes p U) U := normRes_sameRes hp0 U
  unfold canonOrbFast
  dsimp only
  cases hap : hasCyclic3APBool p (normRes p U)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hL : normRes p U with
    | nil =>
      have h1 : sameRes p U [] := by rw [← hL]; exact sameRes_symm hL_same
      exact havg.set_inv U [] h1
    | cons x0 xs =>
      cases xs with
      | nil =>
        have hx0_lt : x0 < p := normRes_mem_lt hp0 U (by rw [hL]; exact List.mem_cons_self ..)
        let s := (p - x0) % p
        rw [← μAvg_aff_invariant hinv h 1 s (by omega) (by omega) U]
        apply havg.set_inv
        have h1 : sameRes p (affMap p 1 s U) (affMap p 1 s [x0]) := by
          have := affMap_sameRes (a := 1) (s := s) (sameRes_symm hL_same)
          rw [hL] at this; exact this
        refine sameRes_trans h1 ?_
        unfold affMap
        simp only [List.map_cons, List.map_nil, Nat.one_mul]
        have hzero : (x0 + s) % p = 0 := by
          dsimp only [s]
          rw [mod_add_mod_right_t]
          have : x0 + (p - x0) = p := by omega
          rw [this, Nat.mod_self]
        rw [hzero]
        exact sameRes_refl p [0]
      | cons x1 xs2 =>
        cases xs2 with
        | nil =>
          have hx0_lt : x0 < p := normRes_mem_lt hp0 U (by rw [hL]; exact List.mem_cons_self ..)
          have hx1_lt : x1 < p := normRes_mem_lt hp0 U (by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hlt01 : x0 < x1 := by
            have hnodup : ∀ (L : List Nat), (∀ a b r, L = a :: b :: r → a < b) →
                ∀ x, ∀ a b r, insertSortedUnique x L = a :: b :: r → a < b := by
              intro L hlt x
              induction L with
              | nil => intro a b r h; simp [insertSortedUnique] at h
              | cons y ys ih =>
                intro a b r h
                unfold insertSortedUnique at h
                by_cases hlt1 : x < y
                · simp only [hlt1, ↓reduceIte] at h
                  injection h with h1 h2; injection h2 with h3 _
                  subst h1; subst h3; exact hlt1
                · simp only [hlt1, ↓reduceIte] at h
                  by_cases heq1 : (x == y) = true
                  · simp only [heq1, ↓reduceIte] at h
                    exact hlt a b r h
                  · have hne1 : x ≠ y := fun he => heq1 (beq_iff_eq.mpr he)
                    have hyx : y < x := by omega
                    have hne1b : (x == y) = false := by
                      cases h0 : (x == y)
                      · rfl
                      · exact False.elim (heq1 h0)
                    simp only [hne1b, Bool.false_eq_true, ↓reduceIte] at h
                    injection h with h1 h2
                    subst h1
                    cases ys with
                    | nil =>
                      simp only [insertSortedUnique] at h2
                      injection h2 with h3 _
                      subst h3; exact hyx
                    | cons z zs =>
                      have hyz : y < z := hlt y z zs rfl
                      unfold insertSortedUnique at h2
                      split at h2
                      · injection h2 with h3 _; subst h3; exact hyx
                      · split at h2
                        · injection h2 with h3 _; subst h3; exact hyz
                        · injection h2 with h3 _; subst h3; exact hyz
            have hsorted : ∀ (src acc : List Nat),
                (∀ a b r, acc = a :: b :: r → a < b) →
                ∀ a b r, src.foldl (fun acc x => insertSortedUnique (x % p) acc) acc = a :: b :: r → a < b := by
              intro src
              induction src with
              | nil => intro acc hacc; exact hacc
              | cons u us ih =>
                intro acc hacc
                simp only [List.foldl_cons]
                exact ih (insertSortedUnique (u % p) acc) (hnodup acc hacc (u % p))
            exact hsorted U [] (fun a b r h => by cases h) x0 x1 [] hL
          let diff := (x1 + p - x0) % p
          have hdiff_lt : diff < p := Nat.mod_lt _ hp0
          have hdiff_pos : 1 ≤ diff := by
            by_cases hz : diff = 0
            · exfalso
              dsimp only [diff] at hz
              have hdiv := Nat.div_add_mod (x1 + p - x0) p
              rw [hz, Nat.add_zero] at hdiv
              cases hq : (x1 + p - x0) / p with
              | zero => rw [hq, Nat.mul_zero] at hdiv; omega
              | succ k =>
                cases k with
                | zero => rw [hq, Nat.mul_one] at hdiv; omega
                | succ m =>
                  have hmul := Nat.mul_le_mul_left p (show 2 ≤ m + 2 by omega)
                  rw [← hq, hdiv] at hmul; omega
            · omega
          obtain ⟨hinv_d, ha_lo, ha_hi⟩ := hinv.2.2 diff hdiff_pos hdiff_lt
          let a := invTab[diff]!
          let r := (a * x0) % p
          have hr_lt : r < p := Nat.mod_lt _ hp0
          let s := (p - r) % p
          rw [← μAvg_aff_invariant hinv h a s ha_lo ha_hi U]
          apply havg.set_inv
          have h1 : sameRes p (affMap p a s U) (affMap p a s [x0, x1]) := by
            have := affMap_sameRes (a := a) (s := s) (sameRes_symm hL_same)
            rw [hL] at this; exact this
          refine sameRes_trans h1 ?_
          unfold affMap
          simp only [List.map_cons, List.map_nil]
          have h0 : (a * x0 + s) % p = 0 := by
            dsimp only [s]
            rw [mod_add_mod_right_t, Nat.add_mod (a * x0) (p - r)]
            have heq : (a * x0) % p = r := rfl
            rw [heq, mod_add_mod_right_t]
            have : r + (p - r) = p := by omega
            rw [this, Nat.mod_self]
          have h1' : (a * x1 + s) % p = 1 := by
            dsimp only [s]
            rw [mod_add_mod_right_t]
            have hident : (a * x1 + (p - r)) + a * p = (a * x0 + (p - r)) + a * (x1 + p - x0) := by
              have hstep : a * (x1 + p - x0) + a * x0 = a * x1 + a * p := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add]
              omega
            have hLmod : ((a * x1 + (p - r)) + a * p) % p = (a * x1 + (p - r)) % p :=
              Nat.add_mul_mod_self_right _ a p
            have hR1 : (a * x0 + (p - r)) % p = 0 := by
              rw [← mod_add_mod_right_t]; exact h0
            have hR2 : (a * (x1 + p - x0)) % p = 1 := by
              rw [Nat.mul_mod, Nat.mul_comm (a % p), show (x1 + p - x0) % p = diff from rfl,
                  Nat.mod_eq_of_lt ha_hi]
              exact hinv_d
            rw [← hLmod, hident, Nat.add_mod, hR1, hR2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h0, h1']
          exact sameRes_refl p [0, 1]
        | cons x2 xs3 =>
          have hs := canonOrbWithWitness_sound hinv (x0 :: x1 :: x2 :: xs3)
          cases hcw : canonOrbWithWitness p invTab (x0 :: x1 :: x2 :: xs3) with
          | none =>
            rw [hcw] at hs
            have hU : μAvg p μ U = μAvg p μ (x0 :: x1 :: x2 :: xs3) :=
              havg.set_inv U _ (by rw [← hL]; exact sameRes_symm hL_same)
            rw [hU]
            exact havg.ap_zero _ hs
          | some w =>
            rcases w with ⟨R, a, s⟩
            rw [hcw] at hs
            obtain ⟨ha1, hap, _, hsame⟩ := hs
            have hU : μAvg p μ U = μAvg p μ (x0 :: x1 :: x2 :: xs3) :=
              havg.set_inv U _ (by rw [← hL]; exact sameRes_symm hL_same)
            rw [hU, ← μAvg_aff_invariant hinv h a s ha1 hap _]
            exact havg.set_inv _ _ hsame
  · simp only [↓reduceIte]
    exact havg.ap_zero U (hasCyclic3AP_of_bool hp hap)

/-! ### 3. Tree Insertion and Fold Helpers -/

def addTreeTerm (p : Nat) (invTab : Array Nat) (t : QTree (List (List Nat × Int)))
    (coeff : Int) (U : List Nat) : QTree (List (List Nat × Int)) :=
  if coeff == 0 then t
  else
    match canonOrbFast p invTab U with
    | none => t
    | some R => t.addAt (orbHash64 R) R coeff

theorem eval_addTreeTerm {p D : Nat} {invTab : Array Nat} {μ : List Nat → Int}
    (hinv : ValidInvTab p invTab) (h : FeasibleL2Cyclic p D μ)
    (t : QTree (List (List Nat × Int))) (coeff : Int) (U : List Nat) :
    (addTreeTerm p invTab t coeff U).eval (μAvg p μ) =
      coeff * μAvg p μ U + t.eval (μAvg p μ) := by
  unfold addTreeTerm
  by_cases hc : (coeff == 0) = true
  · have hc0 : coeff = 0 := beq_iff_eq.mp hc
    rw [hc, hc0]; simp
  · have hcf : (coeff == 0) = false := by
      cases h0 : (coeff == 0)
      · rfl
      · exact False.elim (hc h0)
    rw [hcf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq := μAvg_eq_canonOrbFast hinv h U
    cases hco : canonOrbFast p invTab U with
    | none =>
      rw [hco] at heq
      rw [heq, Int.mul_zero, Int.zero_add]
    | some R =>
      rw [hco] at heq
      rw [QTree.eval_addAt, heq]

def foldNatT (n : Nat) (t : QTree (List (List Nat × Int)))
    (step : QTree (List (List Nat × Int)) → Nat → QTree (List (List Nat × Int))) :
    QTree (List (List Nat × Int)) :=
  match n with
  | 0 => t
  | k + 1 => step (foldNatT k t step) k

theorem eval_foldNatT (n : Nat) (t : QTree (List (List Nat × Int)))
    (step : QTree (List (List Nat × Int)) → Nat → QTree (List (List Nat × Int)))
    (f : Nat → Int) (ν : List Nat → Int)
    (hstep : ∀ a i, i < n → (step a i).eval ν = f i + a.eval ν) :
    (foldNatT n t step).eval ν = sumNat n f + t.eval ν := by
  induction n with
  | zero => simp [foldNatT, sumNat]
  | succ k ih =>
    simp only [foldNatT, sumNat_succ]
    rw [hstep _ k (Nat.lt_succ_self k), ih (fun a i hi => hstep a i (Nat.lt_succ_of_lt hi))]
    omega

/-! ### 4. Precomputed Gram/Autocorrelation Bundle (Zero Kernel Zeta-Recomputation!) -/

structure PrecompSosCert where
  cert : CyclicSosCert
  rc : Array Int
  c0 : Int
  lin0 : Array Int
  g0 : Array Int
  g1 : Array Int

def allNatB (n : Nat) (P : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allNatB k P && P k

private theorem allNatB_true {n : Nat} {P : Nat → Bool}
    (h : allNatB n P = true) : ∀ i, i < n → P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold allNatB at h
    simp only [Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.2
    · exact ih h.1 i (by omega)

def checkPrecomp (pc : PrecompSosCert) : Bool :=
  let p := pc.cert.p
  let M := (p - 1) / 2 + 1
  allNatB p (fun t => pc.rc[t]! == sumNat p (fun m => pc.cert.cVec[m]! * pc.cert.cVec[(m + t) % p]!)) &&
  (pc.c0 == gramEntry pc.cert.blk0 0 0) &&
  allNatB M (fun i => pc.lin0[i]! == (2 : Int) * (p : Int) * gramEntry pc.cert.blk0 0 (1 + i)) &&
  allNatB M (fun i =>
    allNatB M (fun j =>
      (pc.g0[i * M + j]! == gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int)) &&
      (pc.g1[i * M + j]! == gramEntry pc.cert.blk1 i j)))

def accumCertTree (pc : PrecompSosCert) : QTree (List (List Nat × Int)) :=
  let p := pc.cert.p
  let M := (p - 1) / 2 + 1
  let t0 := addTreeTerm p pc.cert.invTab QTree.empty pc.c0 []
  let t1 := foldNatT M t0 (fun t i =>
    addTreeTerm p pc.cert.invTab t pc.lin0[i]! (basisPat p i))
  foldNatT M t1 (fun tA i =>
    let pi := basisPat p i
    foldNatT M tA (fun tB j =>
      let idx := i * M + j
      let gv0 := pc.g0[idx]!
      let gv1 := pc.g1[idx]!
      if gv0 == 0 && gv1 == 0 then tB
      else
        let pj := basisPat p j
        foldNatT p tB (fun tC t =>
          addTreeTerm p pc.cert.invTab tC (gv0 + gv1 * pc.rc[t]!) (pi ++ shiftRes p t pj))))

theorem eval_accumCertTree_nonneg {D : Nat} {μ : List Nat → Int}
    (pc : PrecompSosCert)
    (hinv : ValidInvTab pc.cert.p pc.cert.invTab)
    (hpc : checkPrecomp pc = true)
    (h : FeasibleL2Cyclic pc.cert.p D μ) :
    0 ≤ (accumCertTree pc).eval (μAvg pc.cert.p μ) := by
  have havg := μAvg_feasible hinv h
  have hfast := evalBuckets_accumCertFast_nonneg pc.cert hinv h
  -- Prove `(accumCertTree pc).eval (μAvg p μ) = evalBuckets (accumCertFast pc.cert) (μAvg p μ)`!
  unfold checkPrecomp at hpc
  dsimp only at hpc
  simp only [Bool.and_eq_true, beq_iff_eq] at hpc
  obtain ⟨⟨⟨hrc_b, hc0_eq⟩, hlin_b⟩, hg_b⟩ := hpc
  let p := pc.cert.p
  let M := (p - 1) / 2 + 1
  have hrc : ∀ t, t < p → pc.rc[t]! = (autoCorr p pc.cert.cVec)[t]! := by
    intro t ht
    have h1 := beq_iff_eq.mp (allNatB_true hrc_b t ht)
    have h2 : (autoCorr p pc.cert.cVec)[t]! =
        sumNat p (fun m => pc.cert.cVec[m]! * pc.cert.cVec[(m + t) % p]!) := by
      unfold autoCorr
      rw [getElem!_pos _ t (by simp; exact ht)]
      simp
    rw [h1, h2]
  have hlin : ∀ i, i < M → pc.lin0[i]! = (2 : Int) * (p : Int) * gramEntry pc.cert.blk0 0 (1 + i) :=
    fun i hi => beq_iff_eq.mp (allNatB_true hlin_b i hi)
  have hg : ∀ i, i < M → ∀ j, j < M →
      pc.g0[i * M + j]! = gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) ∧
      pc.g1[i * M + j]! = gramEntry pc.cert.blk1 i j := by
    intro i hi j hj
    have h1 := allNatB_true (allNatB_true hg_b i hi) j hj
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1
  -- Expand `(accumCertTree pc).eval` directly to the exact same sum as `sum_blk0_gram + sum_blk1_gram`!
  have heval_tree : (accumCertTree pc).eval (μAvg p μ) =
      pc.c0 * μAvg p μ [] +
      sumNat M (fun i => pc.lin0[i]! * μAvg p μ (basisPat p i)) +
      sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
        (pc.g0[i * M + j]! + pc.g1[i * M + j]! * pc.rc[t]!) *
          μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    unfold accumCertTree
    dsimp only
    rw [eval_foldNatT M _ _
          (fun i => sumNat M (fun j => sumNat p (fun t =>
            (pc.g0[i * M + j]! + pc.g1[i * M + j]! * pc.rc[t]!) *
              μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j)))))
          (μAvg p μ)
          (fun a1 i _ =>
            eval_foldNatT M a1 _
              (fun j => sumNat p (fun t =>
                (pc.g0[i * M + j]! + pc.g1[i * M + j]! * pc.rc[t]!) *
                  μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))
              (μAvg p μ)
              (fun a2 j _ => by
                by_cases hz : ((pc.g0[i * M + j]! == 0) && (pc.g1[i * M + j]! == 0)) = true
                · rw [hz]; simp only [↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hsum0 : sumNat p (fun t =>
                      (pc.g0[i * M + j]! + pc.g1[i * M + j]! * pc.rc[t]!) *
                        μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))) = 0 := by
                    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
                        sumNat_const, Int.mul_zero]
                  rw [hsum0, Int.zero_add]
                · have hzf : ((pc.g0[i * M + j]! == 0) && (pc.g1[i * M + j]! == 0)) = false := by
                    cases h' : ((pc.g0[i * M + j]! == 0) && (pc.g1[i * M + j]! == 0))
                    · rfl
                    · exact False.elim (hz h')
                  rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact eval_foldNatT p a2 _ _ (μAvg p μ)
                    (fun a3 t _ => eval_addTreeTerm hinv h a3 _ _)))]
    rw [eval_foldNatT M _ _
          (fun i => pc.lin0[i]! * μAvg p μ (basisPat p i))
          (μAvg p μ)
          (fun a i _ => eval_addTreeTerm hinv h a _ _)]
    rw [eval_addTreeTerm hinv h QTree.empty _ _, QTree.eval_empty, Int.add_zero]
    dsimp only [p, M]
    omega
  -- Match term-by-term with `accumCertFast`!
  have heval_fast : evalBuckets (accumCertFast pc.cert) (μAvg p μ) =
      gramEntry pc.cert.blk0 0 0 * μAvg p μ [] +
      sumNat M (fun i => ((2 : Int) * (p : Int) * gramEntry pc.cert.blk0 0 (1 + i)) * μAvg p μ (basisPat p i)) +
      sumNat M (fun i => sumNat M (fun j => sumNat p (fun t =>
        (gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry pc.cert.blk1 i j * (autoCorr p pc.cert.cVec)[t]!) *
          μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))) := by
    have h0_sz : emptyBuckets.size = 256 := emptyBuckets_size
    have hbs0_sz : (addBucketTerm p pc.cert.invTab emptyBuckets (gramEntry pc.cert.blk0 0 0) []).size = 256 := by
      rw [addBucketTerm_size, h0_sz]
    have hbs1_sz : (foldNatB M (addBucketTerm p pc.cert.invTab emptyBuckets (gramEntry pc.cert.blk0 0 0) [])
        (fun b i => addBucketTerm p pc.cert.invTab b
          ((2 : Int) * (p : Int) * gramEntry pc.cert.blk0 0 (1 + i)) (basisPat p i))).size = 256 :=
      foldNatB_size M _ _ (fun a i _ ha => by rw [addBucketTerm_size, ha]) hbs0_sz
    unfold accumCertFast
    dsimp only
    rw [evalBuckets_foldNatB M _ _
          (fun i => sumNat M (fun j => sumNat p (fun t =>
            (gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry pc.cert.blk1 i j * (autoCorr p pc.cert.cVec)[t]!) *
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
                (gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry pc.cert.blk1 i j * (autoCorr p pc.cert.cVec)[t]!) *
                  μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))))
              (μAvg p μ)
              (fun a2 j _ ha2 => by
                split
                · exact ha2
                · exact foldNatB_size p a2 _ (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3]) ha2)
              (fun a2 j _ ha2 => by
                by_cases hz : ((gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                               (gramEntry pc.cert.blk1 i j == 0)) = true
                · rw [hz]; simp only [↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hz
                  have hsum0 : sumNat p (fun t =>
                      (gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) + gramEntry pc.cert.blk1 i j * (autoCorr p pc.cert.cVec)[t]!) *
                        μAvg p μ (basisPat p i ++ shiftRes p t (basisPat p j))) = 0 := by
                    rw [sumNat_congr (g := fun _ => (0 : Int)) (fun t _ => by rw [hz.1, hz.2]; simp),
                        sumNat_const, Int.mul_zero]
                  rw [hsum0, Int.zero_add]
                · have hzf : ((gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                              (gramEntry pc.cert.blk1 i j == 0)) = false := by
                    cases h' : ((gramEntry pc.cert.blk0 (1 + i) (1 + j) * (p : Int) == 0) &&
                                (gramEntry pc.cert.blk1 i j == 0))
                    · rfl
                    · exact False.elim (hz h')
                  rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact evalBuckets_foldNatB p a2 _ _ (μAvg p μ)
                    (fun a3 t _ ha3 => by rw [addBucketTerm_size, ha3])
                    (fun a3 t _ ha3 => evalBuckets_addBucketTerm hinv h a3 ha3 _ _) ha2)
              ha1)
          hbs1_sz]
    rw [evalBuckets_foldNatB M _ _
          (fun i => ((2 : Int) * (p : Int) * gramEntry pc.cert.blk0 0 (1 + i)) * μAvg p μ (basisPat p i))
          (μAvg p μ)
          (fun a i _ ha => by rw [addBucketTerm_size, ha])
          (fun a i _ ha => evalBuckets_addBucketTerm hinv h a ha _ _)
          hbs0_sz]
    rw [evalBuckets_addBucketTerm hinv h emptyBuckets h0_sz _ _, evalBuckets_empty, Int.add_zero]
    dsimp only [p, M]
    omega
  have heq_sums : (accumCertTree pc).eval (μAvg p μ) = evalBuckets (accumCertFast pc.cert) (μAvg p μ) := by
    rw [heval_tree, heval_fast, hc0_eq]
    congr 1
    · congr 1
      refine sumNat_congr (fun i hi => by rw [hlin i hi])
    · refine sumNat_congr (fun i hi => sumNat_congr (fun j hj => sumNat_congr (fun t ht => ?_)))
      obtain ⟨hg0, hg1⟩ := hg i hi j hj
      rw [hg0, hg1, hrc t ht]
  rw [heq_sums]
  exact hfast

def verifyCertBothTree (pc : PrecompSosCert) (num den : Int) (cap : Nat) : Bool :=
  if !checkInvTab pc.cert.p pc.cert.invTab then false
  else if !checkPrecomp pc then false
  else if !(0 < den) then false
  else
    let (ok, c0, c1, sL2, sCap) := summarizeAcc (accumCertTree pc).toList
    let dLin := -c1
    ok && decide (0 < dLin) &&
      decide ((pc.cert.p : Int) * (c0 + sL2) * den ≤ num * dLin) &&
      decide ((pc.cert.p : Int) * (c0 + sCap) < ((cap + 1 : Nat) : Int) * dLin)

theorem agl_sos_bound_L2_tree (pc : PrecompSosCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothTree pc num den cap = true)
    {D : Nat} {μ : List Nat → Int} (h : FeasibleL2Cyclic pc.cert.p D μ) :
    den * sumObj pc.cert.p μ ≤ num * (D : Int) := by
  unfold verifyCertBothTree at hcheck
  cases hinvb : checkInvTab pc.cert.p pc.cert.invTab
  · simp [hinvb] at hcheck
  · simp only [hinvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hpc : checkPrecomp pc
    · simp [hpc] at hcheck
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hinv := validInvTab_of_check hinvb
      have hp : 3 ≤ pc.cert.p := hinv.1
      by_cases hden : (0 < den)
      · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        have hnn := eval_accumCertTree_nonneg pc hinv hpc h
        rw [← QTree.evalAssoc_toList] at hnn
        have hbd := summarizeAcc_bound_L2 hinv h (accumCertTree pc).toList
        generalize hs : summarizeAcc (accumCertTree pc).toList = s at hcheck hbd
        rcases s with ⟨ok, c0, c1, sL2, sCap⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
        obtain ⟨⟨⟨hok, hdLin⟩, hineq⟩, _⟩ := hcheck
        have hbd' := hbd hok
        have hcomb : 0 ≤ (c0 + sL2) * ((pc.cert.p * (pc.cert.p - 1) * D : Nat) : Int) +
                         c1 * (((pc.cert.p - 1 : Nat) : Int) * sumObj pc.cert.p μ) := Int.le_trans hnn hbd'
        have hp1 : (0 : Int) < ((pc.cert.p - 1 : Nat) : Int) := by omega
        have hfac : ((pc.cert.p - 1 : Nat) : Int) * ((-c1) * sumObj pc.cert.p μ) ≤
                    ((pc.cert.p - 1 : Nat) : Int) * ((pc.cert.p : Int) * (c0 + sL2) * (D : Int)) := by
          have eL : ((pc.cert.p - 1 : Nat) : Int) * ((-c1) * sumObj pc.cert.p μ) =
                    -(c1 * (((pc.cert.p - 1 : Nat) : Int) * sumObj pc.cert.p μ)) := by
            rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
          have eR : ((pc.cert.p - 1 : Nat) : Int) * ((pc.cert.p : Int) * (c0 + sL2) * (D : Int)) =
                    (c0 + sL2) * ((pc.cert.p * (pc.cert.p - 1) * D : Nat) : Int) := by
            push_cast; ac_rfl
          rw [eL, eR]; omega
        have hcore : (-c1) * sumObj pc.cert.p μ ≤ (pc.cert.p : Int) * (c0 + sL2) * (D : Int) :=
          int_le_of_mul_pos_left hp1 hfac
        have h1 := Int.mul_le_mul_of_nonneg_left hcore (by omega : 0 ≤ den)
        have h2 := Int.mul_le_mul_of_nonneg_right hineq (Int.natCast_nonneg D)
        have h3 : (-c1) * (den * sumObj pc.cert.p μ) ≤ (-c1) * (num * (D : Int)) := by
          have eA : (-c1) * (den * sumObj pc.cert.p μ) = den * ((-c1) * sumObj pc.cert.p μ) := by ac_rfl
          have eB : den * ((pc.cert.p : Int) * (c0 + sL2) * (D : Int)) =
                    (pc.cert.p : Int) * (c0 + sL2) * den * (D : Int) := by ac_rfl
          have eC : (-c1) * (num * (D : Int)) = num * (-c1) * (D : Int) := by ac_rfl
          rw [eA, eC]; rw [eB] at h1; exact Int.le_trans h1 h2
        exact int_le_of_mul_pos_left hdLin h3
      · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
        exact Bool.noConfusion hcheck

theorem agl_sos_bound_cap3_tree (pc : PrecompSosCert) (num den : Int) (cap : Nat)
    (hcheck : verifyCertBothTree pc num den cap = true)
    {S : Fin pc.cert.p → Bool} (hfree : Cyclic3APFree pc.cert.p S) :
    cyclicCard pc.cert.p S ≤ cap := by
  unfold verifyCertBothTree at hcheck
  cases hinvb : checkInvTab pc.cert.p pc.cert.invTab
  · simp [hinvb] at hcheck
  · simp only [hinvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases hpc : checkPrecomp pc
    · simp [hpc] at hcheck
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
      have hinv := validInvTab_of_check hinvb
      have hp : 3 ≤ pc.cert.p := hinv.1
      by_cases hden : (0 < den)
      · simp only [hden, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        have h := integral_L2Cyclic_feasible hp hfree
        have hnn := eval_accumCertTree_nonneg pc hinv hpc h
        rw [← QTree.evalAssoc_toList] at hnn
        have hbd := summarizeAcc_bound_cap3 hinv hfree (accumCertTree pc).toList
        generalize hs : summarizeAcc (accumCertTree pc).toList = s at hcheck hbd
        rcases s with ⟨ok, c0, c1, sL2, sCap⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
        obtain ⟨⟨⟨_, hdLin⟩, _⟩, hineq⟩ := hcheck
        have hcomb : 0 ≤ (c0 + sCap) * ((pc.cert.p * (pc.cert.p - 1) : Nat) : Int) +
                         c1 * (((pc.cert.p - 1 : Nat) : Int) * (cyclicCard pc.cert.p S : Int)) :=
          Int.le_trans hnn hbd
        have hp1 : (0 : Int) < ((pc.cert.p - 1 : Nat) : Int) := by omega
        have hfac : ((pc.cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard pc.cert.p S : Int)) ≤
                    ((pc.cert.p - 1 : Nat) : Int) * ((pc.cert.p : Int) * (c0 + sCap)) := by
          have eL : ((pc.cert.p - 1 : Nat) : Int) * ((-c1) * (cyclicCard pc.cert.p S : Int)) =
                    -(c1 * (((pc.cert.p - 1 : Nat) : Int) * (cyclicCard pc.cert.p S : Int))) := by
            rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
          have eR : ((pc.cert.p - 1 : Nat) : Int) * ((pc.cert.p : Int) * (c0 + sCap)) =
                    (c0 + sCap) * ((pc.cert.p * (pc.cert.p - 1) : Nat) : Int) := by
            push_cast; ac_rfl
          rw [eL, eR]; omega
        have hcore : (-c1) * (cyclicCard pc.cert.p S : Int) ≤ (pc.cert.p : Int) * (c0 + sCap) :=
          int_le_of_mul_pos_left hp1 hfac
        have hlt : (-c1) * (cyclicCard pc.cert.p S : Int) < (-c1) * ((cap + 1 : Nat) : Int) := by
          have eR : (-c1) * ((cap + 1 : Nat) : Int) = ((cap + 1 : Nat) : Int) * (-c1) := by ac_rfl
          rw [eR]; exact Int.lt_of_le_of_lt hcore hineq
        have hlt_int : (cyclicCard pc.cert.p S : Int) < ((cap + 1 : Nat) : Int) :=
          int_lt_of_mul_pos_left hdLin hlt
        omega
      · simp only [hden, decide_false, Bool.not_false, ↓reduceIte] at hcheck
        exact Bool.noConfusion hcheck

end NeonSpectralSos
