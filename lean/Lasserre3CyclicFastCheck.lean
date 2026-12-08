import Lasserre3CyclicPhaseTheory

/-!
# Shallow Per-Row / Per-Term Split Bridge for Unconstrained `L_3(H_3(Z/pZ))` Duals

Proves `checkDualCertUnconstrained_of_split`: decomposes `checkDualCertUnconstrained`
(which otherwise chains `>200,000` nested `ITrie2.add` thunks across all terms and rows
on `p = 17, 19`) into:
  1. Per-row `pairWits` checks (chunked `≤ 13` rows per `decide`, depth `< 1,000`),
  2. Per-term, per-row `ITrie2` evaluations producing a tiny `nOrbs`-element (`11..17`)
     integer vector per term (each `decide` has depth `< 1,000`),
  3. Final 11-to-17-element arithmetic check on the summed orbit vector.

Feeds directly into `checkDualCertUnconstrained_sound` with ZERO `sorry`, ZERO `native_decide`,
ZERO Mathlib, and strictly standard axioms!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CyclicPhase
open Lasserre3CyclicSOS

/-- Evaluate a single row `i` of `addRowB0`'s quadratic loop into a fresh `ITrie2` (depth `< 1,000`). -/
def b0QuadRowTrie (c : DualCert) (w : Int) (u : List Int) (i : Nat) : ITrie2 :=
  let pI : Int := (c.p : Int)
  let m := c.reps.length
  let ui := u.getD i 0
  if ui == 0 then .empty
  else
    let row_i := c.pairWits.getD i []
    (List.range (m - i)).foldl (fun a2 dj =>
      let j := i + dj
      let uj := u.getD j 0
      if uj == 0 then a2
      else
        let mult : Int := w * pI * ui * uj * (if i == j then 1 else 2)
        let pw_ij := row_i.getD dj []
        pw_ij.foldl (fun a3 pw =>
          match pw with
          | .ap3 _ _ _ => a3
          | .orb _ _ oid => a3.add oid mult) a2) .empty

/-- Evaluate the linear + constant prefix of `addRowB0` into a fresh `ITrie2` (depth `≤ m`). -/
def b0LinTrie (c : DualCert) (w v0 : Int) (u : List Int) : ITrie2 :=
  let pI : Int := (c.p : Int)
  let m := c.reps.length
  let a1 := ITrie2.empty.add 0 (w * v0 * v0)
  (List.range m).foldl (fun a j =>
    let uj := u.getD j 0
    if uj == 0 then a
    else
      let oid := (c.repWits.getD j (1, 0, 0)).2.2
      a.add oid (w * (2 * pI * v0 * uj))) a1

/-- Evaluate a single row `i` of `addRowB1` into a fresh `ITrie2` (depth `< 1,000`). -/
def b1RowTrie (c : DualCert) (rcc rcs rsc rss : List Int) (w : Int) (av bv : List Int) (i : Nat) : ITrie2 :=
  let m := c.reps.length
  let ai := av.getD i 0
  let bi := bv.getD i 0
  if ai == 0 && bi == 0 then .empty
  else
    let row_i := c.pairWits.getD i []
    (List.range (m - i)).foldl (fun a2 dj =>
      let j := i + dj
      let aj := av.getD j 0
      let bj := bv.getD j 0
      if aj == 0 && bj == 0 then a2
      else
        let mult : Int := w * (if i == j then 1 else 2)
        let aa := ai * aj; let ab := ai * bj; let ba := bi * aj; let bb := bi * bj
        let pw_ij := row_i.getD dj []
        (List.range c.p).foldl (fun a3 t =>
          match pw_ij.getD t (.ap3 0 0 0) with
          | .ap3 _ _ _ => a3
          | .orb _ _ oid =>
            let coeff := aa * rcc.getD t 0 + ab * rcs.getD t 0 + ba * rsc.getD t 0 + bb * rss.getD t 0
            a3.add oid (mult * coeff)) a2) .empty

/-- Elementwise addition of two `List Int` vectors of length `n`. -/
def vecAdd (n : Nat) (a b : List Int) : List Int :=
  (List.range n).map (fun k => a.getD k 0 + b.getD k 0)

/-- Extract `[t.get 0, ..., t.get (n-1)]` from an `ITrie2`. -/
def trieToVec (n : Nat) (t : ITrie2) : List Int :=
  (List.range n).map (fun k => t.get k)

/-- Shallow per-row vector evaluation of a single `SOSTerm` (each row uses a fresh `ITrie2`!). -/
def evalTermShallow (c : DualCert) (rcc rcs rsc rss : List Int) (t : SOSTerm) : List Int :=
  let nO := c.orbReps.length
  let m := c.reps.length
  match t with
  | .b0 w v0 u =>
    let init := trieToVec nO (b0LinTrie c w v0 u)
    (List.range m).foldl (fun acc i => vecAdd nO acc (trieToVec nO (b0QuadRowTrie c w u i))) init
  | .b1 w av bv =>
    let init := (List.range nO).map (fun _ => (0 : Int))
    (List.range m).foldl (fun acc i => vecAdd nO acc (trieToVec nO (b1RowTrie c rcc rcs rsc rss w av bv i))) init

/-- Check one row `i` of `pairWits` (depth `< 1,000`). -/
def checkPairWitRow (c : DualCert) (orbTrie : ITrie2) (i : Nat) : Bool :=
  let m := c.reps.length
  let nOrbs := c.orbReps.length
  let row_i := c.pairWits.getD i []
  decide (row_i.length == m - i) &&
  ((List.range (m - i)).all (fun dj =>
    let j := i + dj
    let pw_ij := row_i.getD dj []
    decide (pw_ij.length == c.p) &&
    ((List.range c.p).all (fun t =>
      checkPairWitFast c.p c.invTab nOrbs orbTrie
        (c.reps.getD i 0 ||| shiftMask c.p t (c.reps.getD j 0))
        (pw_ij.getD t (.ap3 0 0 0))))))

/-- Metadata & `repWits` check (fast, excludes `pairWits` and `terms` accumulation). -/
def checkDualCertMeta (c : DualCert) : Bool :=
  let m := c.reps.length
  let nOrbs := c.orbReps.length
  let orbTrie := ITrie2.ofNatListAux 0 .empty c.orbReps
  checkPrimeInv c.p c.invTab &&
  decide (2 ≤ nOrbs) &&
  decide (nOrbs ≤ 1024) &&
  (c.orbReps.getD 0 99 == 0) &&
  (c.orbReps.getD 1 99 == 1) &&
  (c.reps.all (fun r => isSubPB c.p r && decide (popcountP c.p r ≤ 3))) &&
  (c.orbReps.all (fun o => isSubPB c.p o && decide (popcountP c.p o ≤ 6))) &&
  decide (c.repWits.length == m) &&
  decide (c.pairWits.length == m) &&
  decide (c.cosTab.length == c.p) &&
  decide (c.sinTab.length == c.p) &&
  ((List.range m).all (fun j =>
    let (a, b, oid) := c.repWits.getD j (0, 0, nOrbs)
    decide (1 ≤ a) && decide (a < c.p) && decide (b < c.p) && decide (oid < nOrbs) &&
    ((affMap c.p (c.invTab.getD a 0) b (c.reps.getD j 0) : Int) == orbTrie.get oid))) &&
  (c.terms.all (fun t => match t with | .b0 w _ _ => decide (0 ≤ w) | .b1 w _ _ => decide (0 ≤ w)))

/-- Final 11-to-17-element unconstrained bound check directly on a summed `totVec : List Int`. -/
def checkTotVecBound (c : DualCert) (num ubDen : Int) (totVec : List Int) : Bool :=
  let nOrbs := c.orbReps.length
  let B := -totVec.getD 1 0
  let absSlack := sumList (List.range (nOrbs - 2)) (fun k0 =>
    let o := c.orbReps.getD (k0 + 2) 0
    let v := totVec.getD (k0 + 2) 0
    if popcountP c.p o ≤ 3 then
      if 0 < v then v else 0
    else
      if v < 0 then -v else v)
  let A := totVec.getD 0 0 + absSlack
  decide (0 < ubDen) && decide (0 < B) && decide ((c.p : Int) * A * ubDen ≤ num * B)

/-! ### Exact Pointwise Shift-Invariance of `ITrie2.add` Folds -/

private theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (d : α) {k : Nat} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : ((List.range n).map f).length = n := by simp
  rw [list_getD_eq_getElem _ k d (by omega), List.getElem_map, List.getElem_range]

private theorem foldl_trie_shift {α : Type} (L : List α) (step : ITrie2 → α → ITrie2) (k : Nat)
    (hstep : ∀ t1 t2 x, x ∈ L → (step t1 x).get k - t1.get k = (step t2 x).get k - t2.get k) :
    ∀ t1 t2, (L.foldl step t1).get k - t1.get k = (L.foldl step t2).get k - t2.get k := by
  induction L with
  | nil => intro t1 t2; simp
  | cons x xs ih =>
    intro t1 t2
    simp only [List.foldl_cons]
    have h1 := hstep t1 t2 x (List.mem_cons_self ..)
    have h2 := ih (fun a b y hy => hstep a b y (List.mem_cons_of_mem x hy)) (step t1 x) (step t2 x)
    omega

private theorem b0LinTrie_shift (c : DualCert) (w v0 : Int) (u : List Int) (k : Nat)
    (hn1024 : c.orbReps.length ≤ 1024)
    (hrep : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length)
    (acc : ITrie2) :
    let pI : Int := (c.p : Int)
    let a1 := acc.add 0 (w * v0 * v0)
    let a2 := (List.range c.reps.length).foldl (fun a j =>
      let uj := u.getD j 0
      if uj == 0 then a else a.add (c.repWits.getD j (1, 0, 0)).2.2 (w * (2 * pI * v0 * uj))) a1
    a2.get k = acc.get k + (b0LinTrie c w v0 u).get k := by
  intro pI a1 a2
  have h1 : (a1.get k) - acc.get k = ((ITrie2.empty.add 0 (w * v0 * v0)).get k) - ITrie2.empty.get k :=
    by rw [ITrie2.get_add acc 0 k _ (by decide), ITrie2.get_add .empty 0 k _ (by decide)]; omega
  have h2 := foldl_trie_shift (List.range c.reps.length)
    (fun a j => let uj := u.getD j 0; if uj == 0 then a else a.add (c.repWits.getD j (1, 0, 0)).2.2 (w * (2 * pI * v0 * uj)))
    k
    (by
      intro t1 t2 j hj
      have hj' : j < c.reps.length := List.mem_range.mp hj
      have hoid : (c.repWits.getD j (1, 0, 0)).2.2 < 1024 := by have := hrep j hj'; omega
      dsimp only
      split
      · omega
      · rw [ITrie2.get_add t1 _ k _ hoid, ITrie2.get_add t2 _ k _ hoid]; omega)
    a1 (ITrie2.empty.add 0 (w * v0 * v0))
  have hempty : ITrie2.empty.get k = 0 := ITrie2.get_empty k
  unfold b0LinTrie
  dsimp only [a2, a1, pI] at h1 h2 ⊢
  omega

private theorem b0QuadRowTrie_shift (c : DualCert) (w : Int) (u : List Int) (i k : Nat)
    (hi : i < c.reps.length) (hn1024 : c.orbReps.length ≤ 1024)
    (hpw : ∀ dj < c.reps.length - i, ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
      match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (acc : ITrie2) :
    (if u.getD i 0 == 0 then acc else
      (List.range (c.reps.length - i)).foldl (fun a2 dj =>
        if u.getD (i + dj) 0 == 0 then a2 else
          ((c.pairWits.getD i []).getD dj []).foldl (fun a3 pw =>
            match pw with
            | .ap3 _ _ _ => a3
            | .orb _ _ oid => a3.add oid (w * (c.p : Int) * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2))) a2) acc).get k
    = acc.get k + (b0QuadRowTrie c w u i).get k := by
  unfold b0QuadRowTrie
  dsimp only
  split
  · rw [ITrie2.get_empty]; omega
  · have hsh := foldl_trie_shift (List.range (c.reps.length - i))
      (fun a2 dj =>
        if u.getD (i + dj) 0 == 0 then a2 else
          ((c.pairWits.getD i []).getD dj []).foldl (fun a3 pw =>
            match pw with
            | .ap3 _ _ _ => a3
            | .orb _ _ oid => a3.add oid (w * (c.p : Int) * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2))) a2)
      k
      (by
        intro t1 t2 dj hdj
        have hdj' : dj < c.reps.length - i := List.mem_range.mp hdj
        split
        · omega
        · exact foldl_trie_shift ((c.pairWits.getD i []).getD dj []) _ k (by
            intro s1 s2 pw hpw_in
            have hok := hpw dj hdj' pw hpw_in
            cases pw with
            | ap3 _ _ _ => dsimp only; omega
            | orb _ _ oid =>
              have hlt : oid < 1024 := by omega
              rw [ITrie2.get_add s1 oid k _ hlt, ITrie2.get_add s2 oid k _ hlt]; omega) t1 t2)
      acc .empty
    rw [ITrie2.get_empty] at hsh
    have _ := hi
    omega

private theorem b1RowTrie_shift (c : DualCert) (rcc rcs rsc rss : List Int) (w : Int) (av bv : List Int)
    (i k : Nat) (hi : i < c.reps.length) (hn1024 : c.orbReps.length ≤ 1024)
    (hpw : ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (acc : ITrie2) :
    (if (av.getD i 0 == 0 && bv.getD i 0 == 0) then acc else
      (List.range (c.reps.length - i)).foldl (fun a2 dj =>
        if (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) then a2 else
          (List.range c.p).foldl (fun a3 t =>
            match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
            | .ap3 _ _ _ => a3
            | .orb _ _ oid =>
              a3.add oid ((w * (if i == i + dj then 1 else 2)) *
                (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
                 bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0))) a2) acc).get k
    = acc.get k + (b1RowTrie c rcc rcs rsc rss w av bv i).get k := by
  unfold b1RowTrie
  dsimp only
  split
  · rw [ITrie2.get_empty]; omega
  · have hsh := foldl_trie_shift (List.range (c.reps.length - i))
      (fun a2 dj =>
        if (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) then a2 else
          (List.range c.p).foldl (fun a3 t =>
            match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
            | .ap3 _ _ _ => a3
            | .orb _ _ oid =>
              a3.add oid ((w * (if i == i + dj then 1 else 2)) *
                (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
                 bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0))) a2)
      k
      (by
        intro t1 t2 dj hdj
        have hdj' : dj < c.reps.length - i := List.mem_range.mp hdj
        obtain ⟨hlen, hmem⟩ := hpw dj hdj'
        split
        · omega
        · exact foldl_trie_shift (List.range c.p) _ k (by
            intro s1 s2 t ht
            have ht' : t < c.p := List.mem_range.mp ht
            have hpw_in : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) ∈ (c.pairWits.getD i []).getD dj [] := by
              rw [list_getD_eq_getElem _ t _ (by omega)]; exact List.getElem_mem (by omega)
            have hok := hmem _ hpw_in
            cases heq : ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
            | ap3 _ _ _ => dsimp only; omega
            | orb _ _ oid =>
              rw [heq] at hok
              have hlt : oid < 1024 := by omega
              rw [ITrie2.get_add s1 oid k _ hlt, ITrie2.get_add s2 oid k _ hlt]; omega) t1 t2)
      acc .empty
    rw [ITrie2.get_empty] at hsh
    have _ := hi
    omega

private theorem foldl_vecAdd_getD {α : Type} (n : Nat) (L : List α) (f : α → List Int) (k : Nat) (hk : k < n) :
    ∀ init : List Int,
      (L.foldl (fun acc x => vecAdd n acc (f x)) init).getD k 0 =
        init.getD k 0 + sumList L (fun x => (f x).getD k 0) := by
  induction L with
  | nil => intro init; simp [sumList]
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, sumList]
    rw [ih (vecAdd n init (f x))]
    unfold vecAdd
    rw [getD_map_range n _ 0 hk]
    omega

private theorem foldl_trie_eq_sum {α : Type} (L : List α) (step : ITrie2 → α → ITrie2) (rowT : α → ITrie2) (k : Nat)
    (hstep : ∀ acc x, x ∈ L → (step acc x).get k = acc.get k + (rowT x).get k) :
    ∀ acc : ITrie2,
      (L.foldl step acc).get k = acc.get k + sumList L (fun x => (rowT x).get k) := by
  induction L with
  | nil => intro acc; simp [sumList]
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, sumList]
    rw [ih (fun a y hy => hstep a y (List.mem_cons_of_mem x hy)) (step acc x), hstep acc x (List.mem_cons_self ..)]
    omega

private theorem foldl_ext {α β : Type} (L : List β) (f g : α → β → α)
    (h : ∀ a x, f a x = g a x) : ∀ a, L.foldl f a = L.foldl g a := by
  induction L with
  | nil => intro a; rfl
  | cons x xs ih => intro a; simp only [List.foldl_cons, h, ih]

private theorem addRow_term_eq_shallow (c : DualCert) (rcc rcs rsc rss : List Int)
    (hn1024 : c.orbReps.length ≤ 1024)
    (hrep : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length)
    (hpw : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length)
    (t : SOSTerm) (acc : ITrie2) (k : Nat) (hk : k < c.orbReps.length) :
    (match t with
      | .b0 w v0 u => addRowB0 c w v0 u acc
      | .b1 w av bv => addRowB1 c rcc rcs rsc rss w av bv acc).get k =
    acc.get k + (evalTermShallow c rcc rcs rsc rss t).getD k 0 := by
  cases t with
  | b0 w v0 u =>
    unfold addRowB0 evalTermShallow
    dsimp only
    rw [foldl_vecAdd_getD c.orbReps.length (List.range c.reps.length) _ k hk]
    unfold trieToVec
    rw [getD_map_range c.orbReps.length _ 0 hk]
    have hq := foldl_trie_eq_sum (List.range c.reps.length)
      (fun a i =>
        if u.getD i 0 == 0 then a else
          (List.range (c.reps.length - i)).foldl (fun a2 dj =>
            if u.getD (i + dj) 0 == 0 then a2 else
              ((c.pairWits.getD i []).getD dj []).foldl (fun a3 pw =>
                match pw with
                | .ap3 _ _ _ => a3
                | .orb _ _ oid => a3.add oid (w * (c.p : Int) * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2))) a2) a)
      (b0QuadRowTrie c w u) k
      (fun a i hi => b0QuadRowTrie_shift c w u i k (List.mem_range.mp hi) hn1024
        (fun dj hdj => (hpw i (List.mem_range.mp hi) dj hdj).2) a)
      ((List.range c.reps.length).foldl (fun a j =>
        if u.getD j 0 == 0 then a else a.add (c.repWits.getD j (1, 0, 0)).2.2 (w * (2 * (c.p : Int) * v0 * u.getD j 0))) (acc.add 0 (w * v0 * v0)))
    have hlin := b0LinTrie_shift c w v0 u k hn1024 hrep acc
    dsimp only at hlin
    have hcongr : sumList (List.range c.reps.length) (fun i => (b0QuadRowTrie c w u i).get k) =
        sumList (List.range c.reps.length) (fun i => ((List.range c.orbReps.length).map (fun j => (b0QuadRowTrie c w u i).get j)).getD k 0) :=
      sumList_congr (fun i _ => (getD_map_range c.orbReps.length _ 0 hk).symm)
    refine Eq.trans (congrArg (fun (tr : ITrie2) => tr.get k) (foldl_ext (List.range c.reps.length) _
      (fun (a : ITrie2) i =>
        if u.getD i 0 == 0 then a else
          (List.range (c.reps.length - i)).foldl (fun (a2 : ITrie2) dj =>
            if u.getD (i + dj) 0 == 0 then a2 else
              ((c.pairWits.getD i []).getD dj []).foldl (fun (a3 : ITrie2) pw =>
                match pw with
                | .ap3 _ _ _ => a3
                | .orb _ _ oid => a3.add oid (w * (c.p : Int) * u.getD i 0 * u.getD (i + dj) 0 * (if i == i + dj then 1 else 2))) a2) a)
      (fun a i => by
        by_cases h1 : (u.getD i 0 == 0) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
          exact foldl_ext (List.range (c.reps.length - i)) _ _ (fun a2 dj => by
            by_cases h2 : (u.getD (i + dj) 0 == 0) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
              exact foldl_ext ((c.pairWits.getD i []).getD dj []) _ _ (fun a3 pw => by cases pw <;> rfl) a2) a) _)) ?_
    rw [hq, hlin, hcongr]; omega
  | b1 w av bv =>
    unfold addRowB1 evalTermShallow
    dsimp only
    rw [foldl_vecAdd_getD c.orbReps.length (List.range c.reps.length) _ k hk]
    rw [getD_map_range c.orbReps.length _ 0 hk]
    have hq := foldl_trie_eq_sum (List.range c.reps.length)
      (fun a i =>
        if (av.getD i 0 == 0 && bv.getD i 0 == 0) then a else
          (List.range (c.reps.length - i)).foldl (fun a2 dj =>
            if (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) then a2 else
              (List.range c.p).foldl (fun a3 t =>
                match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
                | .ap3 _ _ _ => a3
                | .orb _ _ oid =>
                  a3.add oid ((w * (if i == i + dj then 1 else 2)) *
                    (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
                     bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0))) a2) a)
      (b1RowTrie c rcc rcs rsc rss w av bv) k
      (fun a i hi => b1RowTrie_shift c rcc rcs rsc rss w av bv i k (List.mem_range.mp hi) hn1024
        (fun dj hdj => hpw i (List.mem_range.mp hi) dj hdj) a)
      acc
    have hcongr : sumList (List.range c.reps.length) (fun i => (b1RowTrie c rcc rcs rsc rss w av bv i).get k) =
        sumList (List.range c.reps.length) (fun i => (trieToVec c.orbReps.length (b1RowTrie c rcc rcs rsc rss w av bv i)).getD k 0) :=
      sumList_congr (fun i _ => by unfold trieToVec; exact (getD_map_range c.orbReps.length _ 0 hk).symm)
    refine Eq.trans (congrArg (fun (tr : ITrie2) => tr.get k) (foldl_ext (List.range c.reps.length) _
      (fun (a : ITrie2) i =>
        if (av.getD i 0 == 0 && bv.getD i 0 == 0) then a else
          (List.range (c.reps.length - i)).foldl (fun (a2 : ITrie2) dj =>
            if (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) then a2 else
              (List.range c.p).foldl (fun (a3 : ITrie2) t =>
                match ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) with
                | .ap3 _ _ _ => a3
                | .orb _ _ oid =>
                  a3.add oid ((w * (if i == i + dj then 1 else 2)) *
                    (av.getD i 0 * av.getD (i + dj) 0 * rcc.getD t 0 + av.getD i 0 * bv.getD (i + dj) 0 * rcs.getD t 0 +
                     bv.getD i 0 * av.getD (i + dj) 0 * rsc.getD t 0 + bv.getD i 0 * bv.getD (i + dj) 0 * rss.getD t 0))) a2) a)
      (fun a i => by
        by_cases h1 : (av.getD i 0 == 0 && bv.getD i 0 == 0) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
          exact foldl_ext (List.range (c.reps.length - i)) _ _ (fun a2 dj => by
            by_cases h2 : (av.getD (i + dj) 0 == 0 && bv.getD (i + dj) 0 == 0) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
              exact foldl_ext (List.range c.p) _ _ (fun a3 t => by cases ((c.pairWits.getD i []).getD dj []).getD t (.ap3 0 0 0) <;> rfl) a2) a) acc)) ?_
    rw [hq, hcongr]; omega

/-- **SHALLOW SPLIT SOUNDNESS THEOREM:**
    If `c` passes `checkDualCertMeta`, every row `i < m` passes `checkPairWitRow`,
    every term `t ∈ c.terms` evaluates shallowly to its precomputed `nOrbs`-vector `vec`,
    and the summed `nOrbs`-vector passes `checkTotVecBound`, then
    `checkDualCertUnconstrained c num ubDen = true` — hence the unconditional pure-`L_3` bound holds! -/
theorem checkDualCertUnconstrained_of_split (c : DualCert) (num ubDen : Int)
    (termVecs : List (List Int))
    (hmeta : checkDualCertMeta c = true)
    (hpw_rows : ∀ i < c.reps.length, checkPairWitRow c (ITrie2.ofNatListAux 0 .empty c.orbReps) i = true)
    (hlen_vecs : termVecs.length = c.terms.length)
    (hvecs : ∀ j < c.terms.length,
      evalTermShallow c (autoCorr c.p c.cosTab c.cosTab) (autoCorr c.p c.cosTab c.sinTab)
        (autoCorr c.p c.sinTab c.cosTab) (autoCorr c.p c.sinTab c.sinTab)
        (c.terms.getD j (.b0 0 0 [])) = termVecs.getD j [])
    (hbound : checkTotVecBound c num ubDen
      (termVecs.foldl (fun acc v => vecAdd c.orbReps.length acc v) ((List.range c.orbReps.length).map (fun _ => (0 : Int)))) = true) :
    ∀ (D0 : Int) (μ0 : Nat → Int), CyclicLasserre c.p 3 D0 μ0 →
      ubDen * sumList (List.range c.p) (fun x => μ0 (1 <<< x)) ≤ num * D0 := by
  apply checkDualCertUnconstrained_sound c num ubDen
  unfold checkDualCertMeta at hmeta
  simp only [Bool.and_eq_true] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP_b, hnO_b⟩, hn1024_b⟩, ho0_b⟩, ho1_b⟩, hreps_b⟩, horbs_b⟩, hrepWlen⟩, hpwlen⟩,
          hcoslen⟩, hsinlen⟩, hrepW_b⟩, hterms_b⟩ := hmeta
  have hnO : 2 ≤ c.orbReps.length := of_decide_eq_true hnO_b
  have hn1024 : c.orbReps.length ≤ 1024 := of_decide_eq_true hn1024_b
  have hrep_ok : ∀ j < c.reps.length, (c.repWits.getD j (1, 0, 0)).2.2 < c.orbReps.length := by
    intro j hj
    have h1 := (List.all_eq_true.mp hrepW_b) j (List.mem_range.mpr hj)
    have hlen : c.repWits.length = c.reps.length := of_decide_eq_true (by simpa using hrepWlen)
    have hget : c.repWits.getD j (0, 0, c.orbReps.length) = c.repWits.getD j (1, 0, 0) := by
      rw [list_getD_eq_getElem _ j _ (by omega), list_getD_eq_getElem _ j _ (by omega)]
    rw [← hget]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.2
  have hpw_ok : ∀ i < c.reps.length, ∀ dj < c.reps.length - i,
      ((c.pairWits.getD i []).getD dj []).length = c.p ∧
      ∀ pw ∈ (c.pairWits.getD i []).getD dj [],
        match pw with | .ap3 _ _ _ => True | .orb _ _ oid => oid < c.orbReps.length := by
    intro i hi dj hdj
    have hr := hpw_rows i hi
    unfold checkPairWitRow at hr
    simp only [Bool.and_eq_true] at hr
    have hc := (List.all_eq_true.mp hr.2) dj (List.mem_range.mpr hdj)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    refine ⟨hc.1, fun pw hpw_in => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hpw_in
    have hct := (List.all_eq_true.mp hc.2) t (List.mem_range.mpr (by omega))
    rw [list_getD_eq_getElem _ t (.ap3 0 0 0) ht] at hct
    cases hpw_eq : ((c.pairWits.getD i []).getD dj [])[t] with
    | ap3 _ _ _ => trivial
    | orb a b oid =>
      rw [hpw_eq] at hct
      simp only [checkPairWitFast, Bool.and_eq_true, decide_eq_true_eq] at hct
      exact hct.1.2
  let rcc := autoCorr c.p c.cosTab c.cosTab
  let rcs := autoCorr c.p c.cosTab c.sinTab
  let rsc := autoCorr c.p c.sinTab c.cosTab
  let rss := autoCorr c.p c.sinTab c.sinTab
  let stepFn : ITrie2 → SOSTerm → ITrie2 := fun acc t => match t with
    | SOSTerm.b0 w v0 u => addRowB0 c w v0 u acc
    | SOSTerm.b1 w av bv => addRowB1 c rcc rcs rsc rss w av bv acc
  let tot := c.terms.foldl stepFn ITrie2.empty
  let totVec := termVecs.foldl (fun acc v => vecAdd c.orbReps.length acc v) ((List.range c.orbReps.length).map (fun _ => (0 : Int)))
  have htot_eq : ∀ k < c.orbReps.length, tot.get k = totVec.getD k 0 := by
    intro k hk
    have hfold_tot : ∀ (L : List SOSTerm) (acc : ITrie2),
        (L.foldl stepFn acc).get k = acc.get k + sumList L (fun t => (evalTermShallow c rcc rcs rsc rss t).getD k 0) := by
      intro L; induction L with
      | nil => intro acc; simp [sumList]
      | cons t ts ih =>
        intro acc; simp only [List.foldl_cons, sumList]
        rw [ih (stepFn acc t), addRow_term_eq_shallow c rcc rcs rsc rss hn1024 hrep_ok hpw_ok t acc k hk]
        omega
    have h1 := hfold_tot c.terms ITrie2.empty
    rw [ITrie2.get_empty, Int.zero_add] at h1
    have h2 := foldl_vecAdd_getD c.orbReps.length termVecs (fun v => v) k hk ((List.range c.orbReps.length).map (fun _ => (0 : Int)))
    rw [getD_map_range c.orbReps.length _ 0 hk, Int.zero_add] at h2
    have hsum_idx : ∀ {α : Type} (L : List α) (d : α) (f : α → Int),
        sumList L f = sumList (List.range L.length) (fun j => f (L.getD j d)) := by
      intro α L d f; induction L with
      | nil => rfl
      | cons z zs ih => simp only [sumList, List.length_cons, List.range_succ_eq_map, sumList_cons, sumList_map]; congr 1
    dsimp only [tot, totVec]
    rw [h1, h2, hsum_idx c.terms (.b0 0 0 []), hsum_idx termVecs [], hlen_vecs]
    apply sumList_congr; intro j hj
    rw [hvecs j (List.mem_range.mp hj)]
  unfold checkDualCertUnconstrained
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP_b, hnO_b⟩, hn1024_b⟩, ho0_b⟩, ho1_b⟩, hreps_b⟩, horbs_b⟩,
    hrepWlen⟩, hpwlen⟩, hcoslen⟩, hsinlen⟩, hrepW_b⟩, ?_⟩, hterms_b⟩, ?_⟩
  · rw [List.all_eq_true]; intro i hi; exact hpw_rows i (List.mem_range.mp hi)
  · unfold checkTotVecBound at hbound
    simp only [Bool.and_eq_true] at hbound
    have htr : ∀ (fn : ITrie2 → SOSTerm → ITrie2),
        (∀ a t, fn a t = stepFn a t) →
        ∀ j < c.orbReps.length, (c.terms.foldl fn ITrie2.empty).get j = totVec.getD j 0 := by
      intro fn hfn j hj
      rw [foldl_ext c.terms fn stepFn hfn ITrie2.empty]
      exact htot_eq j hj
    refine ⟨⟨hbound.1.1, ?_⟩, ?_⟩
    · rw [htr _ (fun a t => by cases t <;> rfl) 1 (by omega)]
      exact hbound.1.2
    · have hgoal_sum : ∀ (fn : ITrie2 → SOSTerm → ITrie2),
          (∀ a t, fn a t = stepFn a t) →
          sumList (List.range (c.orbReps.length - 2)) (fun k0 =>
            if popcountP c.p (c.orbReps.getD (k0 + 2) 0) ≤ 3 then
              if 0 < (c.terms.foldl fn ITrie2.empty).get (k0 + 2) then (c.terms.foldl fn ITrie2.empty).get (k0 + 2) else 0
            else if (c.terms.foldl fn ITrie2.empty).get (k0 + 2) < 0 then -(c.terms.foldl fn ITrie2.empty).get (k0 + 2)
            else (c.terms.foldl fn ITrie2.empty).get (k0 + 2)) =
          sumList (List.range (c.orbReps.length - 2)) (fun k0 =>
            if popcountP c.p (c.orbReps.getD (k0 + 2) 0) ≤ 3 then
              if 0 < totVec.getD (k0 + 2) 0 then totVec.getD (k0 + 2) 0 else 0
            else if totVec.getD (k0 + 2) 0 < 0 then -totVec.getD (k0 + 2) 0 else totVec.getD (k0 + 2) 0) := by
        intro fn hfn; apply sumList_congr; intro k0 hk0
        have hk0' : k0 + 2 < c.orbReps.length := by have := List.mem_range.mp hk0; omega
        rw [htr fn hfn (k0 + 2) hk0']
      rw [htr _ (fun a t => by cases t <;> rfl) 0 (by omega),
          htr _ (fun a t => by cases t <;> rfl) 1 (by omega),
          hgoal_sum _ (fun a t => by cases t <;> rfl)]
      exact hbound.2

/-- Helper to prove `∀ i < n, P i = true` from a list of covered chunks `[lo, hi)`. -/
theorem all_lt_of_chunk_bool (P : Nat → Bool) (lo hi : Nat)
    (h : (List.range (hi - lo)).all (fun d => P (lo + d)) = true) :
    ∀ i, lo ≤ i → i < hi → P i = true := by
  intro i hlo hhi
  have h1 := (List.all_eq_true.mp h) (i - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (i - lo) = i by omega] at h1

end Lasserre3CyclicPhase
