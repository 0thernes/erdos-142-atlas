import StrictPrefixReduction

/-!
# Balanced-Tree Strict-Prefix Potential Certificate Engine and Exact `β₃(1..11)`

Zero-Mathlib, zero-`native_decide`, zero-`Classical.choice` (`[propext, Quot.sound]` only)
Lean 4.35.0 engine proving that any closed finite balanced-binary-tree (`BST`) strict-prefix
potential certifies an unconditional all-length affine upper bound
`q * w.count true ≤ p * w.length + M` (via `StrictPrefixReduction.affine_bound_of_strict_prefix`),
paired with a periodic/cyclic witness lift establishing exact `CutoffDensity.IsDensity 3 D p q`.

This module proves the exact two-sided Raff–Zeilberger ladder for every `1 ≤ D ≤ 11`:
* `β₃(1) = β₃(2) = 2/3` (cyclic period 3)
* `β₃(3) = 1/2` (cyclic period 4)
* `β₃(4) = β₃(5) = β₃(6) = β₃(7) = β₃(8) = 4/9` (cyclic period 9)
* `β₃(9) = 2/5` (cyclic period 10)
* `β₃(10) = 4/11` (cyclic period 11)
* `β₃(11) = 1/3` (cyclic period 12)

Companion modules `RothEscapeD13.lean` and `RothEscapeD12.lean` prove `β₃(13..18) = 6/19`,
`β₃(12) = 56/177`, and complete the unconditional kernel proof of P1 Proposition 5.7.
-/

namespace StrictPrefixCertEngine

open CutoffDensity StrictPrefixReduction

/-! ### 1. Finite potential BST and suffix bitmask semantics -/

inductive BST where
  | E : BST
  | N (k v : Nat) (l r : BST) : BST

/-- BST lookup returning `0` when absent. No sortedness invariant is needed for soundness:
    every positive return value comes from an actual `N k v l r` node with `k = x`. -/
def lookup : BST → Nat → Nat
  | BST.E, _ => 0
  | BST.N k v l r, x =>
    if x < k then lookup l x
    else if k < x then lookup r x
    else v

def bitAt (m p2 : Nat) : Bool := (m / p2) % 2 == 1

/-- Generic `3`-AP legality check on the `2D`-bit suffix mask `m` when appending `true`. -/
def ok1Gen (m : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => !(bitAt m (2 ^ d) && bitAt m (2 ^ (2 * d + 1))) && ok1Gen m d

/-- Closedness checker over every node of a finite potential `BST`. -/
def checkAll (p q M modMask : Nat) (ok1Fn : Nat → Bool) (root : BST) : BST → Bool
  | BST.E => true
  | BST.N m v l r =>
    decide (v ≤ M) &&
    (if p < v then decide (v - p ≤ lookup root ((2 * m) % modMask)) else true) &&
    (if ok1Fn m then decide (v + q - p ≤ lookup root ((2 * m + 1) % modMask)) else true) &&
    checkAll p q M modMask ok1Fn root l &&
    checkAll p q M modMask ok1Fn root r

/-- Exact `2D`-bit suffix mask of a Boolean word `w` (bit 0 = most recent bit). -/
def maskOf (D : Nat) (w : List Bool) : Nat :=
  w.foldl (fun acc b => (2 * acc + b.toNat) % (2 ^ (2 * D))) 0

theorem maskOf_nil (D : Nat) : maskOf D [] = 0 := rfl

theorem maskOf_snoc (D : Nat) (w : List Bool) (b : Bool) :
    maskOf D (w ++ [b]) = (2 * maskOf D w + b.toNat) % (2 ^ (2 * D)) := by
  simp [maskOf, List.foldl_append]

private theorem mod_pow2_div_mod2 (x j K : Nat) (hj : j < K) :
    ((x % 2 ^ K) / 2 ^ j) % 2 = (x / 2 ^ j) % 2 := by
  have hK : K = (j + 1) + (K - (j + 1)) := by omega
  have hpow : 2 ^ K = 2 ^ j * (2 * 2 ^ (K - (j + 1))) := by
    conv => lhs; rw [hK, Nat.pow_add, Nat.pow_succ]
    ac_rfl
  have hx : x = 2 ^ K * (x / 2 ^ K) + x % 2 ^ K := (Nat.div_add_mod x (2 ^ K)).symm
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hsplit : x / 2 ^ j = (2 * 2 ^ (K - (j + 1))) * (x / 2 ^ K) + (x % 2 ^ K) / 2 ^ j := by
    have hmul : 2 ^ K * (x / 2 ^ K) = 2 ^ j * ((2 * 2 ^ (K - (j + 1))) * (x / 2 ^ K)) := by
      rw [hpow, Nat.mul_assoc]
    conv => lhs; rw [hx, hmul, Nat.add_comm]
    rw [Nat.add_mul_div_left _ _ hpos, Nat.add_comm]
  rw [hsplit]
  have heven : 2 * 2 ^ (K - (j + 1)) * (x / 2 ^ K) = 2 * (2 ^ (K - (j + 1)) * (x / 2 ^ K)) := by
    ac_rfl
  rw [heven, Nat.mul_add_mod]

private theorem list_snoc_ind (P : List Bool → Prop)
    (hnil : P []) (hsnoc : ∀ u b, P u → P (u ++ [b])) : ∀ w, P w := by
  intro w
  have hrev : ∀ r : List Bool, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons b rs ih => simpa [List.reverse_cons] using hsnoc rs.reverse b ih
  simpa [List.reverse_reverse] using hrev w.reverse

/-- Exact bit semantics of `maskOf D w` for every bit index `j < 2 * D`. -/
theorem maskOf_bit (D : Nat) (w : List Bool) :
    ∀ j, j < 2 * D →
      (maskOf D w / 2 ^ j) % 2 =
        if h : j < w.length then (w[w.length - 1 - j]'(by omega)).toNat else 0 := by
  apply list_snoc_ind (fun w => ∀ j, j < 2 * D →
      (maskOf D w / 2 ^ j) % 2 =
        if h : j < w.length then (w[w.length - 1 - j]'(by omega)).toNat else 0)
  · intro j _
    simp [maskOf_nil]
  · intro u b ih j hj
    rw [maskOf_snoc, mod_pow2_div_mod2 _ j (2 * D) hj]
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one, List.length_append, List.length_singleton]
      have hb : b.toNat < 2 := by cases b <;> decide
      have hmod : (2 * maskOf D u + b.toNat) % 2 = b.toNat := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hmod]
      have hlt : 0 < u.length + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx : u.length + 1 - 1 - 0 = u.length := by omega
      simp only [hidx]
      rw [List.getElem_append_right (Nat.le_refl u.length)]
      simp
    | succ j' =>
      have hdiv2 : (2 * maskOf D u + b.toNat) / 2 = maskOf D u := by
        cases b <;> simp <;> omega
      have hpow : 2 ^ (j' + 1) = 2 * 2 ^ j' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv2, ih j' (by omega)]
      simp only [List.length_append, List.length_singleton]
      by_cases hju : j' < u.length
      · have h1 : j' + 1 < u.length + 1 := by omega
        simp only [hju, h1, ↓reduceDIte]
        have hidx : u.length + 1 - 1 - (j' + 1) = u.length - 1 - j' := by omega
        have hlt2 : u.length + 1 - 1 - (j' + 1) < u.length := by omega
        rw [List.getElem_append_left hlt2]
        have heq : u.length - 1 - j' = u.length + 1 - 1 - (j' + 1) := hidx.symm
        simp only [heq]
      · have h1 : ¬ (j' + 1 < u.length + 1) := by omega
        simp only [hju, h1, ↓reduceDIte]

/-- If `w ++ [true]` is `(3, D)`-admissible, then `ok1Gen (maskOf D w) D = true`. -/
theorem ok1Gen_of_admissible_append {D : Nat} {w : List Bool}
    (hadm : Admissible 3 D (w ++ [true])) :
    ∀ k, k ≤ D → ok1Gen (maskOf D w) k = true := by
  intro k hk
  induction k with
  | zero => rfl
  | succ d ih =>
    unfold ok1Gen
    rw [Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rw [Bool.not_eq_true']
    cases hpair : (bitAt (maskOf D w) (2 ^ d) && bitAt (maskOf D w) (2 ^ (2 * d + 1)))
    · rfl
    · exfalso
      rw [Bool.and_eq_true] at hpair
      rcases hpair with ⟨h1, h2⟩
      unfold bitAt at h1 h2
      simp only [beq_iff_eq] at h1 h2
      have hb1 := maskOf_bit D w d (by omega)
      have hb2 := maskOf_bit D w (2 * d + 1) (by omega)
      rw [hb1] at h1
      rw [hb2] at h2
      have hlt2 : 2 * d + 1 < w.length := by
        by_cases h : 2 * d + 1 < w.length
        · exact h
        · simp [h] at h2
      have hlt1 : d < w.length := by omega
      simp only [hlt1, ↓reduceDIte] at h1
      simp only [hlt2, ↓reduceDIte] at h2
      have hw1 : w[w.length - 1 - d] = true := by
        cases hc : w[w.length - 1 - d]
        · rw [hc] at h1; cases h1
        · rfl
      have hw2 : w[w.length - 1 - (2 * d + 1)] = true := by
        cases hc : w[w.length - 1 - (2 * d + 1)]
        · rw [hc] at h2; cases h2
        · rfl
      apply hadm (w.length - 1 - (2 * d + 1)) (d + 1) (by omega) (by omega)
      intro j
      match j with
      | ⟨0, _⟩ =>
        have hidx : w.length - 1 - (2 * d + 1) + 0 * (d + 1) = w.length - 1 - (2 * d + 1) := by omega
        rw [hidx, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), hw2]
      | ⟨1, _⟩ =>
        have hidx : w.length - 1 - (2 * d + 1) + 1 * (d + 1) = w.length - 1 - d := by omega
        rw [hidx, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), hw1]
      | ⟨2, _⟩ =>
        have hidx : w.length - 1 - (2 * d + 1) + 2 * (d + 1) = w.length := by omega
        rw [hidx, List.getElem?_append_right (Nat.le_refl w.length)]
        simp

private def NodeOK (p q M modMask : Nat) (ok1Fn : Nat → Bool) (root : BST) (m v : Nat) : Prop :=
  v ≤ M ∧
  (p < v → v - p ≤ lookup root ((2 * m) % modMask)) ∧
  (ok1Fn m = true → v + q - p ≤ lookup root ((2 * m + 1) % modMask))

private theorem lookup_nodeOK {p q M modMask : Nat} {ok1Fn : Nat → Bool} {root : BST} :
    ∀ t, checkAll p q M modMask ok1Fn root t = true →
      ∀ x, 0 < lookup t x → NodeOK p q M modMask ok1Fn root x (lookup t x) := by
  intro t
  induction t with
  | E =>
    intro _ x hpos
    simp [lookup] at hpos
  | N k v l r ihl ihr =>
    intro hchk x hpos
    unfold checkAll at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hvM, h0⟩, h1⟩, hl⟩, hr⟩
    unfold lookup at hpos ⊢
    by_cases hlt1 : x < k
    · simp only [hlt1, ↓reduceIte] at hpos ⊢
      exact ihl hl x hpos
    · simp only [hlt1, ↓reduceIte] at hpos ⊢
      by_cases hlt2 : k < x
      · simp only [hlt2, ↓reduceIte] at hpos ⊢
        exact ihr hr x hpos
      · simp only [hlt2, ↓reduceIte] at hpos ⊢
        have hxk : x = k := by omega
        subst hxk
        refine ⟨hvM, ?_, ?_⟩
        · intro hlt
          simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h0
          exact h0
        · intro hok
          simp only [hok, ↓reduceIte, decide_eq_true_eq] at h1
          exact h1

theorem admissible_prefix {k D : Nat} {u v : List Bool}
    (h : Admissible k D (u ++ v)) : Admissible k D u := by
  intro start d hd hD hall
  apply h start d hd hD
  intro j
  have hj := hall j
  have hlt : start + j.val * d < u.length := by
    by_cases h1 : start + j.val * d < u.length
    · exact h1
    · rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  rw [List.getElem?_append_left hlt]
  exact hj

private theorem strictPrefix_prefix {p q : Nat} {u v : List Bool}
    (h : StrictPrefix p q (u ++ v)) : StrictPrefix p q u := by
  intro a b hab hne
  exact h a (b ++ v) (by rw [hab, List.append_assoc]) hne

/-- Recover the state potential as well as the uniform cap. -/
theorem strict_prefix_lookup_of_bst {D p q M : Nat} (hD : 1 ≤ D) (hp : 0 < p) (_hpq : p < q)
    (ok1Fn : Nat → Bool) (root : BST)
    (hok1 : ∀ m, ok1Gen m D = true → ok1Fn m = true)
    (hbase : q - p ≤ lookup root 1)
    (hchk : checkAll p q M (2 ^ (2 * D)) ok1Fn root root = true) :
    ∀ w : List Bool, w ≠ [] → Admissible 3 D w → StrictPrefix p q w →
      score p q w ≤ (lookup root (maskOf D w) : Int) ∧ 0 < lookup root (maskOf D w) := by
  have hmod1 : 1 % (2 ^ (2 * D)) = 1 := by
    apply Nat.mod_eq_of_lt
    have h2 : 2 ≤ 2 * D := by omega
    have hpow : 2 ^ 2 ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by decide) h2
    omega
  have hnonempty : ∀ w : List Bool, w ≠ [] → Admissible 3 D w → StrictPrefix p q w →
      score p q w ≤ (lookup root (maskOf D w) : Int) ∧ 0 < lookup root (maskOf D w) := by
    apply list_snoc_ind (fun w => w ≠ [] → Admissible 3 D w → StrictPrefix p q w →
      score p q w ≤ (lookup root (maskOf D w) : Int) ∧ 0 < lookup root (maskOf D w))
    · intro hne; exact absurd rfl hne
    · intro u b ih _ hadm hsp
      cases u with
      | nil =>
        have hpos1 : 0 < score p q [b] := hsp [b] [] (by simp) (by simp)
        cases b with
        | false =>
          simp [score] at hpos1
          omega
        | true =>
          simp only [List.nil_append]
          have hm1 : maskOf D [true] = 1 := by
            simp only [maskOf, List.foldl_cons, List.foldl_nil, Bool.toNat_true, Nat.mul_zero,
              Nat.zero_add, hmod1]
          rw [hm1]
          have hsc : score p q [true] = (q : Int) - (p : Int) := by
            simp [score]
          rw [hsc]
          omega
      | cons a rest =>
        have hune : (a :: rest) ≠ [] := List.cons_ne_nil a rest
        have huadm : Admissible 3 D (a :: rest) := admissible_prefix hadm
        have husp : StrictPrefix p q (a :: rest) := strictPrefix_prefix hsp
        obtain ⟨hule, hupos⟩ := ih hune huadm husp
        have hnode := lookup_nodeOK root hchk (maskOf D (a :: rest)) hupos
        have hposw : 0 < score p q ((a :: rest) ++ [b]) :=
          hsp ((a :: rest) ++ [b]) [] (by simp) (by simp)
        rw [score_append] at hposw ⊢
        rw [maskOf_snoc]
        cases b with
        | false =>
          have hsb : score p q [false] = -(p : Int) := by simp [score]
          rw [hsb] at hposw ⊢
          have hgtp : p < lookup root (maskOf D (a :: rest)) := by omega
          have hstep := hnode.2.1 hgtp
          simp only [Bool.toNat_false, Nat.add_zero]
          omega
        | true =>
          have hsb : score p q [true] = (q : Int) - (p : Int) := by simp [score]
          rw [hsb] at hposw ⊢
          have hgen : ok1Gen (maskOf D (a :: rest)) D = true :=
            ok1Gen_of_admissible_append hadm D (Nat.le_refl D)
          have hstep := hnode.2.2 (hok1 _ hgen)
          simp only [Bool.toNat_true]
          omega
  exact hnonempty

/-- Core induction: any closed finite potential `BST` bounds every strict-prefix word. -/
theorem strict_prefix_le_of_bst {D p q M : Nat} (hD : 1 ≤ D) (hp : 0 < p) (_hpq : p < q)
    (ok1Fn : Nat → Bool) (root : BST)
    (hok1 : ∀ m, ok1Gen m D = true → ok1Fn m = true)
    (hbase : q - p ≤ lookup root 1)
    (hchk : checkAll p q M (2 ^ (2 * D)) ok1Fn root root = true) :
    ∀ w : List Bool, Admissible 3 D w → StrictPrefix p q w → score p q w ≤ (M : Int) := by
  have hnonempty := strict_prefix_lookup_of_bst hD hp _hpq ok1Fn root hok1 hbase hchk
  intro w hadm hsp
  cases w with
  | nil =>
    simp [score]
  | cons a rest =>
    obtain ⟨hle, hpos⟩ := hnonempty (a :: rest) (List.cons_ne_nil a rest) hadm hsp
    have hnode := lookup_nodeOK root hchk (maskOf D (a :: rest)) hpos
    have hM : lookup root (maskOf D (a :: rest)) ≤ M := hnode.1
    omega

/-- Unconditional all-length affine upper bound certified by a finite `BST` potential. -/
theorem affine_bound_of_bst {D p q M : Nat} (hD : 1 ≤ D) (hp : 0 < p) (hpq : p < q)
    (ok1Fn : Nat → Bool) (root : BST)
    (hok1 : ∀ m, ok1Gen m D = true → ok1Fn m = true)
    (hbase : q - p ≤ lookup root 1)
    (hchk : checkAll p q M (2 ^ (2 * D)) ok1Fn root root = true) :
    ∀ w : List Bool, Admissible 3 D w → q * w.count true ≤ p * w.length + M :=
  affine_bound_of_strict_prefix (strict_prefix_le_of_bst hD hp hpq ok1Fn root hok1 hbase hchk)

/-! ### 2. Periodic and cyclic witness lifts for exact two-sided `IsDensity` -/

/-- Check that periodic repetition of `pat` avoids every 3-AP of step `1 ≤ d ≤ D`. -/
def checkPeriodicFree (pat : List Bool) (D : Nat) : Bool :=
  let P := pat.length
  if P == 0 then false
  else
    (List.range P).all (fun a =>
      (List.range D).all (fun i =>
        let d := i + 1
        !(pat.getD a false && pat.getD ((a + d) % P) false && pat.getD ((a + 2 * d) % P) false)))

/-- Check that `pat` is cyclically 3-AP-free on `ℤ / P ℤ` (forbids every nonzero residue step `d`,
    including the half-turn `d = P / 2` when `P` is even). -/
def checkCyclicFree (pat : List Bool) : Bool :=
  let P := pat.length
  if P == 0 then false
  else
    (List.range P).all (fun a =>
      (List.range (P - 1)).all (fun i =>
        let d := i + 1
        !(pat.getD a false && pat.getD ((a + d) % P) false && pat.getD ((a + 2 * d) % P) false)))

/-- Cyclic 3-AP-freeness implies periodic `(3, D)`-freeness for every cutoff `D < pat.length`. -/
theorem periodic_of_cyclic {pat : List Bool} {D : Nat}
    (hcyc : checkCyclicFree pat = true) (hD : D < pat.length) :
    checkPeriodicFree pat D = true := by
  unfold checkCyclicFree at hcyc
  unfold checkPeriodicFree
  cases hP : pat.length == 0
  · simp only [hP, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hcyc ⊢
    intro a ha i hi
    exact hcyc a ha i (by omega)
  · simp [hP] at hcyc

/-- Length-`n` prefix of the periodic word generated by `pat`. -/
def periodicPrefix (pat : List Bool) (n : Nat) : List Bool :=
  (List.range n).map (fun i => pat.getD (i % pat.length) false)

theorem periodicPrefix_length (pat : List Bool) (n : Nat) :
    (periodicPrefix pat n).length = n := by
  simp [periodicPrefix]

theorem periodicPrefix_admissible {pat : List Bool} {D : Nat}
    (hok : checkPeriodicFree pat D = true) (n : Nat) :
    Admissible 3 D (periodicPrefix pat n) := by
  unfold checkPeriodicFree at hok
  have hPpos : 0 < pat.length := by
    cases h0 : pat.length == 0
    · simp only [beq_eq_false_iff_ne] at h0; omega
    · simp [h0] at hok
  have h0f : (pat.length == 0) = false := beq_false_of_ne (by omega)
  simp only [h0f, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hok
  intro start d hd hD hall
  have hget : ∀ j : Fin 3, pat.getD ((start + j.val * d) % pat.length) false = true := by
    intro j
    have hj := hall j
    unfold periodicPrefix at hj
    by_cases hlt : start + j.val * d < n
    · rw [List.getElem?_eq_getElem (by simp [hlt])] at hj
      simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hj
      exact hj
    · rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj
  have h0 := hget ⟨0, by decide⟩
  have h1 := hget ⟨1, by decide⟩
  have h2 := hget ⟨2, by decide⟩
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
  have hchk := hok (start % pat.length) (Nat.mod_lt start hPpos) (d - 1) (by omega)
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1] at hchk
  have hm1 : (start % pat.length + d) % pat.length = (start + d) % pat.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hm2 : (start % pat.length + 2 * d) % pat.length = (start + 2 * d) % pat.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hm1, hm2, h0, h1, h2] at hchk
  cases hchk

private theorem map_getD_range_eq (pat : List Bool) :
    (List.range pat.length).map (fun i => pat.getD i false) = pat := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem count_periodic_block (pat : List Bool) (k : Nat) :
    ((List.range (k * pat.length)).map (fun i => pat.getD (i % pat.length) false)).count true =
      k * pat.count true := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * pat.length = k * pat.length + pat.length := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, List.range_add, List.map_append, List.count_append, ih]
    have hblock : ((List.range pat.length).map (fun x => k * pat.length + x)).map
        (fun i => pat.getD (i % pat.length) false) = pat := by
      rw [List.map_map]
      have hcongr : (List.range pat.length).map (fun x => pat.getD ((k * pat.length + x) % pat.length) false) =
          (List.range pat.length).map (fun x => pat.getD x false) := by
        apply List.map_congr_left
        intro x hx
        have hlt : x < pat.length := List.mem_range.mp hx
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      exact hcongr.trans (map_getD_range_eq pat)
    rw [hblock, Nat.add_mul, Nat.one_mul]

/-- Lower bound from periodic repetition: `ones(pat) * n ≤ |pat| * ones(periodicPrefix pat n) + |pat| * ones(pat)`. -/
theorem periodicPrefix_lower (pat : List Bool) (hP : 0 < pat.length) (n : Nat) :
    pat.count true * n ≤ pat.length * (periodicPrefix pat n).count true + pat.length * pat.count true := by
  have hn : n = (n / pat.length) * pat.length + n % pat.length := by
    have := Nat.div_add_mod n pat.length
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr : n % pat.length < pat.length := Nat.mod_lt n hP
  have hcnt : (n / pat.length) * pat.count true ≤ (periodicPrefix pat n).count true := by
    unfold periodicPrefix
    have hsplit : List.range n =
        List.range ((n / pat.length) * pat.length) ++
        (List.range (n % pat.length)).map (fun x => (n / pat.length) * pat.length + x) := by
      conv => lhs; rw [hn, List.range_add]
    rw [hsplit, List.map_append, List.count_append, count_periodic_block]
    omega
  have h1 : pat.count true * ((n / pat.length) * pat.length) ≤
      pat.length * (periodicPrefix pat n).count true := by
    have := Nat.mul_le_mul_left pat.length hcnt
    have e : pat.count true * ((n / pat.length) * pat.length) =
        pat.length * ((n / pat.length) * pat.count true) := by ac_rfl
    rw [e]; exact this
  have h2 : pat.count true * (n % pat.length) ≤ pat.length * pat.count true := by
    have := Nat.mul_le_mul_left (pat.count true) (Nat.le_of_lt hr)
    have e : pat.count true * pat.length = pat.length * pat.count true := Nat.mul_comm _ _
    omega
  have h3 : pat.count true * n =
      pat.count true * ((n / pat.length) * pat.length) + pat.count true * (n % pat.length) := by
    conv => lhs; rw [hn, Nat.mul_add]
  omega

/-- Combined two-sided `CutoffDensity.IsDensity` from a periodic witness and an affine upper bound. -/
theorem isDensity_of_periodic_and_upper {D a b upperError : Nat} {pat : List Bool}
    (hP : 0 < pat.length) (hb : 0 < b)
    (hratio : pat.count true * b = a * pat.length)
    (hfree : checkPeriodicFree pat D = true)
    (hupper : ∀ w : List Bool, Admissible 3 D w → b * w.count true ≤ a * w.length + upperError) :
    IsDensity 3 D a b := by
  apply of_finite_bounds hb hupper
  intro n
  refine ⟨periodicPrefix pat n, periodicPrefix_length pat n, periodicPrefix_admissible hfree n, ?_⟩
  have hlow := periodicPrefix_lower pat hP n
  have hmul := Nat.mul_le_mul_left b hlow
  have h1 : b * (pat.count true * n) = pat.length * (a * n) := by
    calc b * (pat.count true * n) = (pat.count true * b) * n := by ac_rfl
    _ = (a * pat.length) * n := by rw [hratio]
    _ = pat.length * (a * n) := by ac_rfl
  have h2 : b * (pat.length * (periodicPrefix pat n).count true + pat.length * pat.count true) =
      pat.length * (b * (periodicPrefix pat n).count true + b * pat.count true) := by
    rw [Nat.mul_add, Nat.mul_add]
    congr 1 <;> ac_rfl
  rw [h1, h2] at hmul
  exact Nat.le_of_mul_le_mul_left hmul hP

/-! ### 3. Certified two-sided Raff–Zeilberger ladder for `1 ≤ D ≤ 11` -/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-! #### Cutoff `D = 1` (`β₃(1) ≤ 2/3`, 2 strict-prefix states, `M = 2`) -/

private def ok1_1 (m : Nat) : Bool :=
  !(bitAt m 1 && bitAt m 2)

private theorem ok1_1_of_gen (m : Nat) (h : ok1Gen m 1 = true) : ok1_1 m = true := by
  simpa [ok1_1, ok1Gen, Bool.and_assoc] using h

private def t1_0 : BST := (BST.N 3 2 (BST.N 1 1 BST.E BST.E) BST.E)

def tree1 : BST := t1_0

theorem upper_D1 : ∀ w : List Bool, Admissible 3 1 w → 3 * w.count true ≤ 2 * w.length + 2 :=
  affine_bound_of_bst (D := 1) (p := 2) (q := 3) (M := 2)
    (by decide) (by decide) (by decide) ok1_1 tree1
    ok1_1_of_gen (by decide) (by decide)


/-! #### Cutoff `D = 3` (`β₃(3) ≤ 1/2`, 8 strict-prefix states, `M = 3`) -/

private def ok1_3 (m : Nat) : Bool :=
  !(bitAt m 4 && bitAt m 32) &&
  !(bitAt m 2 && bitAt m 8) &&
  !(bitAt m 1 && bitAt m 2)

private theorem ok1_3_of_gen (m : Nat) (h : ok1Gen m 3 = true) : ok1_3 m = true := by
  simpa [ok1_3, ok1Gen, Bool.and_assoc] using h

private def t3_0 : BST := (BST.N 26 1 (BST.N 6 1 (BST.N 3 2 (BST.N 1 1 BST.E BST.E) BST.E) (BST.N 13 2 BST.E BST.E)) (BST.N 44 1 (BST.N 27 3 BST.E BST.E) (BST.N 54 2 BST.E BST.E)))

def tree3 : BST := t3_0

theorem upper_D3 : ∀ w : List Bool, Admissible 3 3 w → 2 * w.count true ≤ 1 * w.length + 3 :=
  affine_bound_of_bst (D := 3) (p := 1) (q := 2) (M := 3)
    (by decide) (by decide) (by decide) ok1_3 tree3
    ok1_3_of_gen (by decide) (by decide)


/-! #### Cutoff `D = 4` (`β₃(4) ≤ 4/9`, 27 strict-prefix states, `M = 16`) -/

private def ok1_4 (m : Nat) : Bool :=
  !(bitAt m 8 && bitAt m 128) &&
  !(bitAt m 4 && bitAt m 32) &&
  !(bitAt m 2 && bitAt m 8) &&
  !(bitAt m 1 && bitAt m 2)

private theorem ok1_4_of_gen (m : Nat) (h : ok1Gen m 4 = true) : ok1_4 m = true := by
  simpa [ok1_4, ok1Gen, Bool.and_assoc] using h

private def t4_0 : BST := (BST.N 44 3 (BST.N 11 11 (BST.N 5 6 (BST.N 2 1 (BST.N 1 5 BST.E BST.E) (BST.N 3 10 BST.E BST.E)) (BST.N 10 2 (BST.N 6 6 BST.E BST.E) BST.E)) (BST.N 25 7 (BST.N 13 11 (BST.N 12 2 BST.E BST.E) (BST.N 22 7 BST.E BST.E)) (BST.N 27 16 (BST.N 26 7 BST.E BST.E) BST.E))) (BST.N 101 8 (BST.N 52 3 (BST.N 50 3 (BST.N 45 12 BST.E BST.E) (BST.N 51 12 BST.E BST.E)) (BST.N 90 8 (BST.N 54 12 BST.E BST.E) BST.E)) (BST.N 202 4 (BST.N 108 8 (BST.N 102 8 BST.E BST.E) (BST.N 180 4 BST.E BST.E)) (BST.N 216 4 (BST.N 204 4 BST.E BST.E) BST.E))))

def tree4 : BST := t4_0

theorem upper_D4 : ∀ w : List Bool, Admissible 3 4 w → 9 * w.count true ≤ 4 * w.length + 16 :=
  affine_bound_of_bst (D := 4) (p := 4) (q := 9) (M := 16)
    (by decide) (by decide) (by decide) ok1_4 tree4
    ok1_4_of_gen (by decide) (by decide)


/-! #### Cutoff `D = 9` (`β₃(9) ≤ 2/5`, 162 strict-prefix states, `M = 12`) -/

private def ok1_9 (m : Nat) : Bool :=
  !(bitAt m 256 && bitAt m 131072) &&
  !(bitAt m 128 && bitAt m 32768) &&
  !(bitAt m 64 && bitAt m 8192) &&
  !(bitAt m 32 && bitAt m 2048) &&
  !(bitAt m 16 && bitAt m 512) &&
  !(bitAt m 8 && bitAt m 128) &&
  !(bitAt m 4 && bitAt m 32) &&
  !(bitAt m 2 && bitAt m 8) &&
  !(bitAt m 1 && bitAt m 2)

private theorem ok1_9_of_gen (m : Nat) (h : ok1Gen m 9 = true) : ok1_9 m = true := by
  simpa [ok1_9, ok1Gen, Bool.and_assoc] using h

private def t9_0 : BST := (BST.N 90 6 (BST.N 25 5 (BST.N 10 2 (BST.N 3 6 (BST.N 2 1 (BST.N 1 3 BST.E BST.E) BST.E) (BST.N 6 4 (BST.N 5 4 BST.E BST.E) BST.E)) (BST.N 13 7 (BST.N 12 2 (BST.N 11 7 BST.E BST.E) BST.E) (BST.N 22 5 BST.E BST.E))) (BST.N 50 3 (BST.N 44 3 (BST.N 27 10 (BST.N 26 5 BST.E BST.E) BST.E) (BST.N 45 8 BST.E BST.E)) (BST.N 54 8 (BST.N 52 3 (BST.N 51 8 BST.E BST.E) BST.E) (BST.N 88 1 BST.E BST.E)))) (BST.N 209 4 (BST.N 108 6 (BST.N 102 6 (BST.N 101 6 (BST.N 100 1 BST.E BST.E) BST.E) (BST.N 104 1 BST.E BST.E)) (BST.N 202 4 (BST.N 180 4 (BST.N 177 4 BST.E BST.E) BST.E) (BST.N 204 4 BST.E BST.E))) (BST.N 404 2 (BST.N 355 7 (BST.N 354 2 (BST.N 216 4 BST.E BST.E) BST.E) (BST.N 360 2 BST.E BST.E)) (BST.N 419 7 (BST.N 418 2 (BST.N 408 2 BST.E BST.E) BST.E) (BST.N 432 2 BST.E BST.E)))))
private def t9_1 : BST := (BST.N 2838 6 (BST.N 1442 3 (BST.N 865 5 (BST.N 809 5 (BST.N 721 5 (BST.N 710 5 BST.E BST.E) BST.E) (BST.N 838 5 (BST.N 837 5 BST.E BST.E) BST.E)) (BST.N 1420 3 (BST.N 1419 8 (BST.N 1418 3 BST.E BST.E) BST.E) (BST.N 1421 8 BST.E BST.E))) (BST.N 1676 3 (BST.N 1674 3 (BST.N 1619 8 (BST.N 1618 3 BST.E BST.E) BST.E) (BST.N 1675 8 BST.E BST.E)) (BST.N 1731 8 (BST.N 1730 3 (BST.N 1677 8 BST.E BST.E) BST.E) (BST.N 2836 1 BST.E BST.E)))) (BST.N 3354 6 (BST.N 3236 1 (BST.N 2884 1 (BST.N 2842 6 (BST.N 2840 1 BST.E BST.E) BST.E) (BST.N 2885 6 BST.E BST.E)) (BST.N 3350 6 (BST.N 3348 1 (BST.N 3238 6 BST.E BST.E) BST.E) (BST.N 3352 1 BST.E BST.E))) (BST.N 5684 4 (BST.N 3462 6 (BST.N 3461 6 (BST.N 3460 1 BST.E BST.E) BST.E) (BST.N 5676 4 BST.E BST.E)) (BST.N 5771 9 (BST.N 5770 4 (BST.N 5769 4 BST.E BST.E) BST.E) (BST.N 6476 4 BST.E BST.E)))))
private def t9_2 : BST := BST.N 709 5 t9_0 t9_1
private def t9_3 : BST := (BST.N 13416 2 (BST.N 11368 2 (BST.N 6922 4 (BST.N 6705 4 (BST.N 6701 9 (BST.N 6700 4 BST.E BST.E) BST.E) (BST.N 6921 4 (BST.N 6708 4 BST.E BST.E) BST.E)) (BST.N 6925 9 (BST.N 6924 4 (BST.N 6923 9 BST.E BST.E) BST.E) (BST.N 11352 2 BST.E BST.E))) (BST.N 12953 7 (BST.N 11542 7 (BST.N 11540 2 (BST.N 11538 2 BST.E BST.E) BST.E) (BST.N 12952 2 BST.E BST.E)) (BST.N 13402 7 (BST.N 13400 2 (BST.N 13394 2 BST.E BST.E) BST.E) (BST.N 13410 2 BST.E BST.E)))) (BST.N 23081 5 (BST.N 13848 2 (BST.N 13844 2 (BST.N 13843 7 (BST.N 13842 2 BST.E BST.E) BST.E) (BST.N 13846 7 BST.E BST.E)) (BST.N 13851 12 (BST.N 13850 7 (BST.N 13849 7 BST.E BST.E) BST.E) (BST.N 23077 5 BST.E BST.E))) (BST.N 27686 5 (BST.N 25906 5 (BST.N 23085 10 (BST.N 23084 5 BST.E BST.E) BST.E) (BST.N 26804 5 BST.E BST.E)) (BST.N 27700 5 (BST.N 27698 5 (BST.N 27692 5 BST.E BST.E) BST.E) (BST.N 27702 10 BST.E BST.E)))))
private def t9_4 : BST := (BST.N 107217 6 (BST.N 55400 3 (BST.N 51813 8 (BST.N 46170 8 (BST.N 46168 3 (BST.N 46162 3 BST.E BST.E) BST.E) (BST.N 51812 3 BST.E BST.E)) (BST.N 55384 3 (BST.N 55372 3 (BST.N 53608 3 BST.E BST.E) BST.E) (BST.N 55396 3 BST.E BST.E))) (BST.N 92340 6 (BST.N 92324 1 (BST.N 92308 1 (BST.N 55404 8 BST.E BST.E) BST.E) (BST.N 92336 1 BST.E BST.E)) (BST.N 107090 2 (BST.N 103626 6 (BST.N 103624 1 BST.E BST.E) BST.E) (BST.N 107216 2 BST.E BST.E)))) (BST.N 180836 2 (BST.N 110792 1 (BST.N 110768 1 (BST.N 110745 6 (BST.N 110744 1 BST.E BST.E) BST.E) (BST.N 110769 6 BST.E BST.E)) (BST.N 152360 2 (BST.N 110808 6 (BST.N 110800 1 BST.E BST.E) BST.E) (BST.N 166724 2 BST.E BST.E))) (BST.N 207252 4 (BST.N 184617 4 (BST.N 181088 2 (BST.N 180932 2 BST.E BST.E) BST.E) (BST.N 184680 4 BST.E BST.E)) (BST.N 221538 4 (BST.N 221490 4 (BST.N 214434 4 BST.E BST.E) BST.E) (BST.N 221616 4 BST.E BST.E)))))
private def t9_5 : BST := BST.N 46154 3 t9_3 t9_4
private def t9_6 : BST := BST.N 6697 4 t9_2 t9_5

def tree9 : BST := t9_6

theorem upper_D9 : ∀ w : List Bool, Admissible 3 9 w → 5 * w.count true ≤ 2 * w.length + 12 :=
  affine_bound_of_bst (D := 9) (p := 2) (q := 5) (M := 12)
    (by decide) (by decide) (by decide) ok1_9 tree9
    ok1_9_of_gen (by decide) (by decide)


/-! #### Cutoff `D = 10` (`β₃(10) ≤ 4/11`, 585 strict-prefix states, `M = 32`) -/

private def ok1_10 (m : Nat) : Bool :=
  !(bitAt m 512 && bitAt m 524288) &&
  !(bitAt m 256 && bitAt m 131072) &&
  !(bitAt m 128 && bitAt m 32768) &&
  !(bitAt m 64 && bitAt m 8192) &&
  !(bitAt m 32 && bitAt m 2048) &&
  !(bitAt m 16 && bitAt m 512) &&
  !(bitAt m 8 && bitAt m 128) &&
  !(bitAt m 4 && bitAt m 32) &&
  !(bitAt m 2 && bitAt m 8) &&
  !(bitAt m 1 && bitAt m 2)

private theorem ok1_10_of_gen (m : Nat) (h : ok1Gen m 10 = true) : ok1_10 m = true := by
  simpa [ok1_10, ok1Gen, Bool.and_assoc] using h

private def t10_0 : BST := (BST.N 49 9 (BST.N 20 2 (BST.N 6 10 (BST.N 3 14 (BST.N 2 3 (BST.N 1 7 BST.E BST.E) BST.E) (BST.N 5 10 BST.E BST.E)) (BST.N 12 6 (BST.N 11 17 (BST.N 10 6 BST.E BST.E) BST.E) (BST.N 13 17 BST.E BST.E))) (BST.N 27 24 (BST.N 25 13 (BST.N 24 2 (BST.N 22 13 BST.E BST.E) BST.E) (BST.N 26 13 BST.E BST.E)) (BST.N 44 9 (BST.N 41 9 BST.E BST.E) (BST.N 45 20 BST.E BST.E)))) (BST.N 98 5 (BST.N 82 5 (BST.N 52 9 (BST.N 51 20 (BST.N 50 9 BST.E BST.E) BST.E) (BST.N 54 20 BST.E BST.E)) (BST.N 88 5 (BST.N 83 16 BST.E BST.E) (BST.N 90 16 BST.E BST.E))) (BST.N 104 5 (BST.N 101 16 (BST.N 100 5 (BST.N 99 16 BST.E BST.E) BST.E) (BST.N 102 16 BST.E BST.E)) (BST.N 164 1 (BST.N 108 16 BST.E BST.E) (BST.N 165 12 BST.E BST.E)))))
private def t10_1 : BST := (BST.N 393 8 (BST.N 208 1 (BST.N 197 12 (BST.N 180 12 (BST.N 177 12 (BST.N 176 1 BST.E BST.E) BST.E) (BST.N 196 1 BST.E BST.E)) (BST.N 202 12 (BST.N 200 1 (BST.N 198 12 BST.E BST.E) BST.E) (BST.N 204 12 BST.E BST.E))) (BST.N 353 8 (BST.N 330 8 (BST.N 216 12 (BST.N 209 12 BST.E BST.E) BST.E) (BST.N 332 8 BST.E BST.E)) (BST.N 355 19 (BST.N 354 8 BST.E BST.E) (BST.N 360 8 BST.E BST.E)))) (BST.N 419 19 (BST.N 404 8 (BST.N 396 8 (BST.N 395 19 (BST.N 394 8 BST.E BST.E) BST.E) (BST.N 397 19 BST.E BST.E)) (BST.N 417 8 (BST.N 408 8 BST.E BST.E) (BST.N 418 8 BST.E BST.E))) (BST.N 706 4 (BST.N 664 4 (BST.N 660 4 (BST.N 432 8 BST.E BST.E) BST.E) (BST.N 665 15 BST.E BST.E)) (BST.N 708 4 (BST.N 707 15 BST.E BST.E) (BST.N 709 15 BST.E BST.E)))))
private def t10_2 : BST := BST.N 166 12 t10_0 t10_1
private def t10_3 : BST := (BST.N 1413 11 (BST.N 816 4 (BST.N 790 15 (BST.N 786 4 (BST.N 721 15 (BST.N 720 4 BST.E BST.E) BST.E) (BST.N 788 4 BST.E BST.E)) (BST.N 808 4 (BST.N 794 15 (BST.N 792 4 BST.E BST.E) BST.E) (BST.N 809 15 BST.E BST.E))) (BST.N 838 15 (BST.N 836 4 (BST.N 835 15 (BST.N 834 4 BST.E BST.E) BST.E) (BST.N 837 15 BST.E BST.E)) (BST.N 865 15 (BST.N 864 4 BST.E BST.E) (BST.N 1330 11 BST.E BST.E)))) (BST.N 1588 11 (BST.N 1420 11 (BST.N 1418 11 (BST.N 1417 11 (BST.N 1414 11 BST.E BST.E) BST.E) (BST.N 1419 22 BST.E BST.E)) (BST.N 1442 11 (BST.N 1421 22 BST.E BST.E) (BST.N 1580 11 BST.E BST.E))) (BST.N 1670 11 (BST.N 1619 22 (BST.N 1618 11 (BST.N 1617 11 BST.E BST.E) BST.E) (BST.N 1669 11 BST.E BST.E)) (BST.N 1674 11 (BST.N 1673 11 BST.E BST.E) (BST.N 1675 22 BST.E BST.E)))))
private def t10_4 : BST := (BST.N 3160 7 (BST.N 2828 7 (BST.N 2660 7 (BST.N 1730 11 (BST.N 1729 11 (BST.N 1677 22 BST.E BST.E) BST.E) (BST.N 1731 22 BST.E BST.E)) (BST.N 2826 7 (BST.N 2661 18 BST.E BST.E) (BST.N 2827 18 BST.E BST.E))) (BST.N 2840 7 (BST.N 2836 7 (BST.N 2834 7 (BST.N 2829 18 BST.E BST.E) BST.E) (BST.N 2838 18 BST.E BST.E)) (BST.N 2884 7 (BST.N 2842 18 BST.E BST.E) (BST.N 2885 18 BST.E BST.E)))) (BST.N 3346 7 (BST.N 3338 7 (BST.N 3236 7 (BST.N 3234 7 (BST.N 3176 7 BST.E BST.E) BST.E) (BST.N 3238 18 BST.E BST.E)) (BST.N 3340 7 (BST.N 3339 18 BST.E BST.E) (BST.N 3341 18 BST.E BST.E))) (BST.N 3458 7 (BST.N 3352 7 (BST.N 3350 18 (BST.N 3348 7 BST.E BST.E) BST.E) (BST.N 3354 18 BST.E BST.E)) (BST.N 3460 7 (BST.N 3459 18 BST.E BST.E) (BST.N 3461 18 BST.E BST.E)))))
private def t10_5 : BST := BST.N 1676 11 t10_3 t10_4
private def t10_6 : BST := BST.N 710 15 t10_2 t10_5
private def t10_7 : BST := (BST.N 6321 14 (BST.N 5672 3 (BST.N 5656 3 (BST.N 5652 3 (BST.N 5322 14 (BST.N 5320 3 BST.E BST.E) BST.E) (BST.N 5654 14 BST.E BST.E)) (BST.N 5659 25 (BST.N 5658 14 (BST.N 5657 14 BST.E BST.E) BST.E) (BST.N 5668 3 BST.E BST.E))) (BST.N 5769 14 (BST.N 5684 14 (BST.N 5680 3 (BST.N 5676 14 BST.E BST.E) BST.E) (BST.N 5768 3 BST.E BST.E)) (BST.N 5771 25 (BST.N 5770 14 BST.E BST.E) (BST.N 6320 3 BST.E BST.E)))) (BST.N 6682 14 (BST.N 6676 3 (BST.N 6472 3 (BST.N 6468 3 (BST.N 6352 3 BST.E BST.E) BST.E) (BST.N 6476 14 BST.E BST.E)) (BST.N 6680 3 (BST.N 6678 14 BST.E BST.E) (BST.N 6681 14 BST.E BST.E))) (BST.N 6697 14 (BST.N 6693 14 (BST.N 6692 3 (BST.N 6683 25 BST.E BST.E) BST.E) (BST.N 6696 3 BST.E BST.E)) (BST.N 6701 25 (BST.N 6700 14 BST.E BST.E) (BST.N 6704 3 BST.E BST.E)))))
private def t10_8 : BST := (BST.N 11368 10 (BST.N 6924 14 (BST.N 6920 3 (BST.N 6917 14 (BST.N 6916 3 (BST.N 6708 14 BST.E BST.E) BST.E) (BST.N 6918 14 BST.E BST.E)) (BST.N 6922 14 (BST.N 6921 14 BST.E BST.E) (BST.N 6923 25 BST.E BST.E))) (BST.N 11316 10 (BST.N 11308 10 (BST.N 10644 10 (BST.N 6925 25 BST.E BST.E) BST.E) (BST.N 11314 10 BST.E BST.E)) (BST.N 11345 10 (BST.N 11318 21 BST.E BST.E) (BST.N 11352 10 BST.E BST.E)))) (BST.N 12953 21 (BST.N 12705 10 (BST.N 11542 21 (BST.N 11540 10 (BST.N 11538 10 BST.E BST.E) BST.E) (BST.N 12642 10 BST.E BST.E)) (BST.N 12945 10 (BST.N 12937 10 BST.E BST.E) (BST.N 12952 10 BST.E BST.E))) (BST.N 13386 10 (BST.N 13364 10 (BST.N 13362 10 (BST.N 13356 10 BST.E BST.E) BST.E) (BST.N 13366 21 BST.E BST.E)) (BST.N 13400 10 (BST.N 13394 10 BST.E BST.E) (BST.N 13402 21 BST.E BST.E)))))
private def t10_9 : BST := BST.N 6705 14 t10_7 t10_8
private def t10_10 : BST := (BST.N 22628 6 (BST.N 13844 10 (BST.N 13836 10 (BST.N 13834 10 (BST.N 13833 10 (BST.N 13416 10 BST.E BST.E) BST.E) (BST.N 13835 21 BST.E BST.E)) (BST.N 13842 10 (BST.N 13841 10 (BST.N 13837 21 BST.E BST.E) BST.E) (BST.N 13843 21 BST.E BST.E))) (BST.N 13851 32 (BST.N 13849 21 (BST.N 13848 10 (BST.N 13846 21 BST.E BST.E) BST.E) (BST.N 13850 21 BST.E BST.E)) (BST.N 21289 17 (BST.N 21288 6 BST.E BST.E) (BST.N 22616 6 BST.E BST.E)))) (BST.N 23081 17 (BST.N 22736 6 (BST.N 22690 6 (BST.N 22636 17 (BST.N 22632 6 BST.E BST.E) BST.E) (BST.N 22704 6 BST.E BST.E)) (BST.N 23077 17 (BST.N 23076 6 BST.E BST.E) (BST.N 23080 6 BST.E BST.E))) (BST.N 25411 17 (BST.N 25284 6 (BST.N 23085 28 (BST.N 23084 17 BST.E BST.E) BST.E) (BST.N 25410 6 BST.E BST.E)) (BST.N 25890 6 (BST.N 25874 6 BST.E BST.E) (BST.N 25904 6 BST.E BST.E)))))
private def t10_11 : BST := (BST.N 27674 17 (BST.N 26804 17 (BST.N 26732 17 (BST.N 26725 17 (BST.N 26724 6 (BST.N 26712 6 BST.E BST.E) BST.E) (BST.N 26728 6 BST.E BST.E)) (BST.N 26788 6 (BST.N 26772 6 BST.E BST.E) (BST.N 26800 6 BST.E BST.E))) (BST.N 27668 6 (BST.N 27666 6 (BST.N 26832 6 (BST.N 26820 6 BST.E BST.E) BST.E) (BST.N 27667 17 BST.E BST.E)) (BST.N 27672 6 (BST.N 27670 17 BST.E BST.E) (BST.N 27673 17 BST.E BST.E)))) (BST.N 27700 17 (BST.N 27688 6 (BST.N 27684 6 (BST.N 27682 6 (BST.N 27675 28 BST.E BST.E) BST.E) (BST.N 27686 17 BST.E BST.E)) (BST.N 27696 6 (BST.N 27692 17 BST.E BST.E) (BST.N 27698 17 BST.E BST.E))) (BST.N 42577 13 (BST.N 35425 8 (BST.N 35409 8 (BST.N 27702 28 BST.E BST.E) BST.E) (BST.N 42576 2 BST.E BST.E)) (BST.N 42579 24 (BST.N 42578 13 BST.E BST.E) (BST.N 45232 2 BST.E BST.E)))))
private def t10_12 : BST := BST.N 25906 17 t10_10 t10_11
private def t10_13 : BST := BST.N 13410 10 t10_9 t10_12
private def t10_14 : BST := BST.N 3462 18 t10_6 t10_13
private def t10_15 : BST := (BST.N 51780 2 (BST.N 46160 2 (BST.N 45408 2 (BST.N 45272 13 (BST.N 45264 2 (BST.N 45256 2 BST.E BST.E) BST.E) (BST.N 45380 2 BST.E BST.E)) (BST.N 46152 2 (BST.N 45473 13 (BST.N 45472 2 BST.E BST.E) BST.E) (BST.N 46154 13 BST.E BST.E))) (BST.N 50820 2 (BST.N 46170 24 (BST.N 46168 13 (BST.N 46162 13 BST.E BST.E) BST.E) (BST.N 50568 2 BST.E BST.E)) (BST.N 51748 2 (BST.N 50822 13 BST.E BST.E) (BST.N 51749 13 BST.E BST.E)))) (BST.N 53456 2 (BST.N 51813 24 (BST.N 51809 13 (BST.N 51808 2 (BST.N 51781 13 BST.E BST.E) BST.E) (BST.N 51812 13 BST.E BST.E)) (BST.N 53448 2 (BST.N 53424 2 BST.E BST.E) (BST.N 53450 13 BST.E BST.E))) (BST.N 53600 2 (BST.N 53545 13 (BST.N 53544 2 (BST.N 53464 13 BST.E BST.E) BST.E) (BST.N 53576 2 BST.E BST.E)) (BST.N 53640 2 (BST.N 53608 13 BST.E BST.E) (BST.N 53664 2 BST.E BST.E)))))
private def t10_16 : BST := (BST.N 55396 13 (BST.N 55347 24 (BST.N 55340 13 (BST.N 55336 2 (BST.N 55334 13 (BST.N 55333 13 BST.E BST.E) BST.E) (BST.N 55337 13 BST.E BST.E)) (BST.N 55345 13 (BST.N 55344 2 (BST.N 55341 24 BST.E BST.E) BST.E) (BST.N 55346 13 BST.E BST.E))) (BST.N 55372 13 (BST.N 55364 2 (BST.N 55350 24 (BST.N 55348 13 BST.E BST.E) BST.E) (BST.N 55368 2 BST.E BST.E)) (BST.N 55384 13 (BST.N 55376 2 BST.E BST.E) (BST.N 55392 2 BST.E BST.E)))) (BST.N 90466 9 (BST.N 84521 10 (BST.N 70818 4 (BST.N 55404 24 (BST.N 55400 13 BST.E BST.E) BST.E) (BST.N 70850 4 BST.E BST.E)) (BST.N 85156 9 (BST.N 85154 9 BST.E BST.E) (BST.N 85158 20 BST.E BST.E))) (BST.N 92336 9 (BST.N 92308 9 (BST.N 90946 9 (BST.N 90544 9 BST.E BST.E) BST.E) (BST.N 92324 9 BST.E BST.E)) (BST.N 101644 9 (BST.N 92340 20 BST.E BST.E) (BST.N 103498 9 BST.E BST.E)))))
private def t10_17 : BST := BST.N 55332 2 t10_15 t10_16
private def t10_18 : BST := (BST.N 110680 9 (BST.N 107090 9 (BST.N 103626 20 (BST.N 103618 9 (BST.N 103563 20 (BST.N 103562 9 BST.E BST.E) BST.E) (BST.N 103624 9 BST.E BST.E)) (BST.N 106928 9 (BST.N 106900 11 (BST.N 106772 3 BST.E BST.E) BST.E) (BST.N 107089 9 BST.E BST.E))) (BST.N 107217 20 (BST.N 107201 9 (BST.N 107153 9 (BST.N 107091 20 BST.E BST.E) BST.E) (BST.N 107216 9 BST.E BST.E)) (BST.N 110668 9 (BST.N 110666 9 BST.E BST.E) (BST.N 110674 9 BST.E BST.E)))) (BST.N 110744 9 (BST.N 110696 9 (BST.N 110692 9 (BST.N 110690 9 (BST.N 110682 20 BST.E BST.E) BST.E) (BST.N 110694 20 BST.E BST.E)) (BST.N 110729 9 (BST.N 110700 20 BST.E BST.E) (BST.N 110737 9 BST.E BST.E))) (BST.N 110792 9 (BST.N 110768 9 (BST.N 110753 9 (BST.N 110745 20 BST.E BST.E) BST.E) (BST.N 110769 20 BST.E BST.E)) (BST.N 110808 20 (BST.N 110800 9 BST.E BST.E) (BST.N 141637 11 BST.E BST.E)))))
private def t10_19 : BST := (BST.N 207122 5 (BST.N 181892 5 (BST.N 170316 16 (BST.N 170308 5 (BST.N 169042 6 (BST.N 166481 8 BST.E BST.E) BST.E) (BST.N 170312 5 BST.E BST.E)) (BST.N 181088 5 (BST.N 180932 5 BST.E BST.E) (BST.N 181089 16 BST.E BST.E))) (BST.N 184680 16 (BST.N 184648 5 (BST.N 184617 16 (BST.N 184616 5 BST.E BST.E) BST.E) (BST.N 184672 5 BST.E BST.E)) (BST.N 203289 16 (BST.N 203288 5 BST.E BST.E) (BST.N 206996 5 BST.E BST.E)))) (BST.N 214178 5 (BST.N 207252 16 (BST.N 207236 5 (BST.N 207126 16 (BST.N 207124 5 BST.E BST.E) BST.E) (BST.N 207248 5 BST.E BST.E)) (BST.N 213800 7 (BST.N 213545 10 BST.E BST.E) (BST.N 213856 5 BST.E BST.E))) (BST.N 214432 5 (BST.N 214306 5 (BST.N 214182 16 (BST.N 214180 5 BST.E BST.E) BST.E) (BST.N 214402 5 BST.E BST.E)) (BST.N 221332 5 (BST.N 214434 16 BST.E BST.E) (BST.N 221336 5 BST.E BST.E)))))
private def t10_20 : BST := BST.N 141701 11 t10_18 t10_19
private def t10_21 : BST := BST.N 103561 9 t10_17 t10_20
private def t10_22 : BST := (BST.N 271000 5 (BST.N 221488 5 (BST.N 221388 16 (BST.N 221380 5 (BST.N 221364 16 (BST.N 221360 5 BST.E BST.E) BST.E) (BST.N 221384 5 BST.E BST.E)) (BST.N 221458 5 (BST.N 221400 16 (BST.N 221392 5 BST.E BST.E) BST.E) (BST.N 221474 5 BST.E BST.E))) (BST.N 221584 5 (BST.N 221536 5 (BST.N 221506 5 (BST.N 221490 16 BST.E BST.E) BST.E) (BST.N 221538 16 BST.E BST.E)) (BST.N 221616 16 (BST.N 221600 5 BST.E BST.E) (BST.N 270996 5 BST.E BST.E)))) (BST.N 340624 1 (BST.N 332962 4 (BST.N 303764 5 (BST.N 283402 7 (BST.N 283274 7 BST.E BST.E) BST.E) (BST.N 313952 4 BST.E BST.E)) (BST.N 338085 13 (BST.N 338084 2 BST.E BST.E) (BST.N 340616 1 BST.E BST.E))) (BST.N 363784 1 (BST.N 362176 1 (BST.N 361864 1 (BST.N 340632 12 BST.E BST.E) BST.E) (BST.N 362178 12 BST.E BST.E)) (BST.N 369234 12 (BST.N 369232 1 BST.E BST.E) (BST.N 369296 1 BST.E BST.E)))))
private def t10_23 : BST := (BST.N 428356 1 (BST.N 414248 1 (BST.N 406578 12 (BST.N 406562 4 (BST.N 400136 4 (BST.N 369360 12 BST.E BST.E) BST.E) (BST.N 406576 1 BST.E BST.E)) (BST.N 413993 12 (BST.N 413992 1 BST.E BST.E) (BST.N 414244 1 BST.E BST.E))) (BST.N 427090 6 (BST.N 414496 1 (BST.N 414472 1 (BST.N 414252 12 BST.E BST.E) BST.E) (BST.N 414504 12 BST.E BST.E)) (BST.N 427600 3 (BST.N 427091 17 BST.E BST.E) (BST.N 427712 1 BST.E BST.E)))) (BST.N 442665 12 (BST.N 428804 1 (BST.N 428364 12 (BST.N 428360 4 (BST.N 428357 12 BST.E BST.E) BST.E) (BST.N 428612 1 BST.E BST.E)) (BST.N 428868 12 (BST.N 428864 4 BST.E BST.E) (BST.N 442664 1 BST.E BST.E))) (BST.N 442728 12 (BST.N 442720 1 (BST.N 442696 1 (BST.N 442672 1 BST.E BST.E) BST.E) (BST.N 442721 12 BST.E BST.E)) (BST.N 442768 1 (BST.N 442760 1 BST.E BST.E) (BST.N 442776 12 BST.E BST.E)))))
private def t10_24 : BST := BST.N 369344 1 t10_22 t10_23
private def t10_25 : BST := (BST.N 577738 15 (BST.N 443200 1 (BST.N 442980 12 (BST.N 442948 1 (BST.N 442916 1 (BST.N 442800 12 BST.E BST.E) BST.E) (BST.N 442976 1 BST.E BST.E)) (BST.N 443076 12 (BST.N 443072 1 (BST.N 443012 1 BST.E BST.E) BST.E) (BST.N 443168 1 BST.E BST.E))) (BST.N 566804 3 (BST.N 542000 1 (BST.N 541992 1 (BST.N 443232 12 BST.E BST.E) BST.E) (BST.N 566548 3 BST.E BST.E)) (BST.N 577730 4 (BST.N 577674 7 BST.E BST.E) (BST.N 577736 4 BST.E BST.E)))) (BST.N 664880 4 (BST.N 609440 4 (BST.N 608418 4 (BST.N 607528 1 (BST.N 607396 4 BST.E BST.E) BST.E) (BST.N 608432 4 BST.E BST.E)) (BST.N 659788 9 (BST.N 659786 9 BST.E BST.E) (BST.N 664852 4 BST.E BST.E))) (BST.N 681264 8 (BST.N 666896 4 (BST.N 665925 11 (BST.N 665874 4 BST.E BST.E) BST.E) (BST.N 676170 9 BST.E BST.E)) (BST.N 722308 4 (BST.N 722084 4 BST.E BST.E) (BST.N 722336 4 BST.E BST.E)))))
private def t10_26 : BST := (BST.N 829008 8 (BST.N 738468 8 (BST.N 723728 4 (BST.N 723330 4 (BST.N 723218 4 (BST.N 722624 4 BST.E BST.E) BST.E) (BST.N 723344 4 BST.E BST.E)) (BST.N 724356 8 (BST.N 724352 4 BST.E BST.E) (BST.N 727569 8 BST.E BST.E))) (BST.N 813157 19 (BST.N 813153 8 (BST.N 813125 11 (BST.N 738720 8 BST.E BST.E) BST.E) (BST.N 813156 8 BST.E BST.E)) (BST.N 828497 8 (BST.N 827986 8 BST.E BST.E) (BST.N 828504 8 BST.E BST.E)))) (BST.N 885442 8 (BST.N 856728 8 (BST.N 854182 13 (BST.N 854181 13 (BST.N 854180 2 BST.E BST.E) BST.E) (BST.N 856714 8 BST.E BST.E)) (BST.N 857736 8 (BST.N 857225 8 BST.E BST.E) (BST.N 885330 8 BST.E BST.E))) (BST.N 885953 8 (BST.N 885600 8 (BST.N 885552 8 (BST.N 885456 8 BST.E BST.E) BST.E) (BST.N 885897 8 BST.E BST.E)) (BST.N 886152 8 (BST.N 885960 8 BST.E BST.E) (BST.N 886464 8 BST.E BST.E)))))
private def t10_27 : BST := BST.N 722528 4 t10_25 t10_26
private def t10_28 : BST := BST.N 442784 1 t10_24 t10_27
private def t10_29 : BST := BST.N 221348 5 t10_21 t10_28
private def t10_30 : BST := BST.N 45233 13 t10_14 t10_29

def tree10 : BST := t10_30

theorem upper_D10 : ∀ w : List Bool, Admissible 3 10 w → 11 * w.count true ≤ 4 * w.length + 32 :=
  affine_bound_of_bst (D := 10) (p := 4) (q := 11) (M := 32)
    (by decide) (by decide) (by decide) ok1_10 tree10
    ok1_10_of_gen (by decide) (by decide)


/-! #### Cutoff `D = 11` (`β₃(11) ≤ 1/3`, 2618 strict-prefix states, `M = 10`) -/

private def ok1_11 (m : Nat) : Bool :=
  !(bitAt m 1024 && bitAt m 2097152) &&
  !(bitAt m 512 && bitAt m 524288) &&
  !(bitAt m 256 && bitAt m 131072) &&
  !(bitAt m 128 && bitAt m 32768) &&
  !(bitAt m 64 && bitAt m 8192) &&
  !(bitAt m 32 && bitAt m 2048) &&
  !(bitAt m 16 && bitAt m 512) &&
  !(bitAt m 8 && bitAt m 128) &&
  !(bitAt m 4 && bitAt m 32) &&
  !(bitAt m 2 && bitAt m 8) &&
  !(bitAt m 1 && bitAt m 2)

private theorem ok1_11_of_gen (m : Nat) (h : ok1Gen m 11 = true) : ok1_11 m = true := by
  simpa [ok1_11, ok1Gen, Bool.and_assoc] using h

private def t11_0 : BST := (BST.N 51 6 (BST.N 22 4 (BST.N 10 2 (BST.N 3 4 (BST.N 2 1 (BST.N 1 2 BST.E BST.E) BST.E) (BST.N 6 3 (BST.N 5 3 BST.E BST.E) BST.E)) (BST.N 13 5 (BST.N 12 2 (BST.N 11 5 BST.E BST.E) BST.E) (BST.N 20 1 BST.E BST.E))) (BST.N 41 3 (BST.N 26 4 (BST.N 25 4 (BST.N 24 1 BST.E BST.E) BST.E) (BST.N 27 7 BST.E BST.E)) (BST.N 49 3 (BST.N 45 6 (BST.N 44 3 BST.E BST.E) BST.E) (BST.N 50 3 BST.E BST.E)))) (BST.N 101 5 (BST.N 88 2 (BST.N 82 2 (BST.N 54 6 (BST.N 52 3 BST.E BST.E) BST.E) (BST.N 83 5 BST.E BST.E)) (BST.N 99 5 (BST.N 98 2 (BST.N 90 5 BST.E BST.E) BST.E) (BST.N 100 2 BST.E BST.E))) (BST.N 165 4 (BST.N 108 5 (BST.N 104 2 (BST.N 102 5 BST.E BST.E) BST.E) (BST.N 164 1 BST.E BST.E)) (BST.N 177 4 (BST.N 176 1 (BST.N 166 4 BST.E BST.E) BST.E) (BST.N 180 4 BST.E BST.E)))))
private def t11_1 : BST := (BST.N 408 3 (BST.N 353 3 (BST.N 208 1 (BST.N 200 1 (BST.N 198 4 (BST.N 197 4 BST.E BST.E) BST.E) (BST.N 204 4 (BST.N 202 4 BST.E BST.E) BST.E)) (BST.N 330 3 (BST.N 216 4 (BST.N 209 4 BST.E BST.E) BST.E) (BST.N 332 3 BST.E BST.E))) (BST.N 394 3 (BST.N 360 3 (BST.N 355 6 (BST.N 354 3 BST.E BST.E) BST.E) (BST.N 393 3 BST.E BST.E)) (BST.N 397 6 (BST.N 396 3 (BST.N 395 6 BST.E BST.E) BST.E) (BST.N 404 3 BST.E BST.E)))) (BST.N 708 2 (BST.N 660 2 (BST.N 419 6 (BST.N 418 3 (BST.N 417 3 BST.E BST.E) BST.E) (BST.N 432 3 BST.E BST.E)) (BST.N 706 2 (BST.N 665 5 (BST.N 664 2 BST.E BST.E) BST.E) (BST.N 707 5 BST.E BST.E))) (BST.N 786 2 (BST.N 720 2 (BST.N 710 5 (BST.N 709 5 BST.E BST.E) BST.E) (BST.N 721 5 BST.E BST.E)) (BST.N 792 2 (BST.N 790 5 (BST.N 788 2 BST.E BST.E) BST.E) (BST.N 794 5 BST.E BST.E)))))
private def t11_2 : BST := BST.N 196 1 t11_0 t11_1
private def t11_3 : BST := (BST.N 1421 7 (BST.N 1328 1 (BST.N 837 5 (BST.N 834 2 (BST.N 816 2 (BST.N 809 5 BST.E BST.E) BST.E) (BST.N 836 2 (BST.N 835 5 BST.E BST.E) BST.E)) (BST.N 865 5 (BST.N 864 2 (BST.N 838 5 BST.E BST.E) BST.E) (BST.N 1320 1 BST.E BST.E))) (BST.N 1416 1 (BST.N 1413 4 (BST.N 1412 1 (BST.N 1330 4 BST.E BST.E) BST.E) (BST.N 1414 4 BST.E BST.E)) (BST.N 1419 7 (BST.N 1418 4 (BST.N 1417 4 BST.E BST.E) BST.E) (BST.N 1420 4 BST.E BST.E)))) (BST.N 1618 4 (BST.N 1580 4 (BST.N 1572 1 (BST.N 1442 4 (BST.N 1440 1 BST.E BST.E) BST.E) (BST.N 1576 1 BST.E BST.E)) (BST.N 1616 1 (BST.N 1588 4 (BST.N 1584 1 BST.E BST.E) BST.E) (BST.N 1617 4 BST.E BST.E))) (BST.N 1670 4 (BST.N 1668 1 (BST.N 1632 1 (BST.N 1619 7 BST.E BST.E) BST.E) (BST.N 1669 4 BST.E BST.E)) (BST.N 1674 4 (BST.N 1673 4 (BST.N 1672 1 BST.E BST.E) BST.E) (BST.N 1675 7 BST.E BST.E)))))
private def t11_4 : BST := (BST.N 2884 3 (BST.N 2826 3 (BST.N 2641 3 (BST.N 1729 4 (BST.N 1728 1 (BST.N 1677 7 BST.E BST.E) BST.E) (BST.N 1731 7 (BST.N 1730 4 BST.E BST.E) BST.E)) (BST.N 2661 6 (BST.N 2660 3 (BST.N 2657 3 BST.E BST.E) BST.E) (BST.N 2825 3 BST.E BST.E))) (BST.N 2836 3 (BST.N 2829 6 (BST.N 2828 3 (BST.N 2827 6 BST.E BST.E) BST.E) (BST.N 2834 3 BST.E BST.E)) (BST.N 2842 6 (BST.N 2840 3 (BST.N 2838 6 BST.E BST.E) BST.E) (BST.N 2881 3 BST.E BST.E)))) (BST.N 3338 3 (BST.N 3234 3 (BST.N 3160 3 (BST.N 3153 3 (BST.N 2885 6 BST.E BST.E) BST.E) (BST.N 3176 3 BST.E BST.E)) (BST.N 3265 3 (BST.N 3238 6 (BST.N 3236 3 BST.E BST.E) BST.E) (BST.N 3337 3 BST.E BST.E))) (BST.N 3348 3 (BST.N 3341 6 (BST.N 3340 3 (BST.N 3339 6 BST.E BST.E) BST.E) (BST.N 3346 3 BST.E BST.E)) (BST.N 3354 6 (BST.N 3352 3 (BST.N 3350 6 BST.E BST.E) BST.E) (BST.N 3457 3 BST.E BST.E)))))
private def t11_5 : BST := BST.N 1676 4 t11_3 t11_4
private def t11_6 : BST := BST.N 808 2 t11_2 t11_5
private def t11_7 : BST := (BST.N 5684 5 (BST.N 5652 2 (BST.N 5314 2 (BST.N 3461 6 (BST.N 3460 3 (BST.N 3459 6 BST.E BST.E) BST.E) (BST.N 5282 2 (BST.N 3462 6 BST.E BST.E) BST.E)) (BST.N 5650 2 (BST.N 5322 5 (BST.N 5320 2 BST.E BST.E) BST.E) (BST.N 5651 5 BST.E BST.E))) (BST.N 5659 8 (BST.N 5657 5 (BST.N 5656 2 (BST.N 5654 5 BST.E BST.E) BST.E) (BST.N 5658 5 BST.E BST.E)) (BST.N 5676 5 (BST.N 5672 2 (BST.N 5668 2 BST.E BST.E) BST.E) (BST.N 5680 2 BST.E BST.E)))) (BST.N 6321 5 (BST.N 5770 5 (BST.N 5768 2 (BST.N 5763 5 (BST.N 5762 2 BST.E BST.E) BST.E) (BST.N 5769 5 BST.E BST.E)) (BST.N 6307 5 (BST.N 6306 2 (BST.N 5771 8 BST.E BST.E) BST.E) (BST.N 6320 2 BST.E BST.E))) (BST.N 6530 2 (BST.N 6472 2 (BST.N 6468 2 (BST.N 6352 2 BST.E BST.E) BST.E) (BST.N 6476 5 BST.E BST.E)) (BST.N 6675 5 (BST.N 6674 2 (BST.N 6531 5 BST.E BST.E) BST.E) (BST.N 6676 2 BST.E BST.E)))))
private def t11_8 : BST := (BST.N 6922 5 (BST.N 6704 2 (BST.N 6693 5 (BST.N 6682 5 (BST.N 6681 5 (BST.N 6680 2 BST.E BST.E) BST.E) (BST.N 6692 2 (BST.N 6683 8 BST.E BST.E) BST.E)) (BST.N 6700 5 (BST.N 6697 5 (BST.N 6696 2 BST.E BST.E) BST.E) (BST.N 6701 8 BST.E BST.E))) (BST.N 6916 2 (BST.N 6914 2 (BST.N 6708 5 (BST.N 6705 5 BST.E BST.E) BST.E) (BST.N 6915 5 BST.E BST.E)) (BST.N 6920 2 (BST.N 6918 5 (BST.N 6917 5 BST.E BST.E) BST.E) (BST.N 6921 5 BST.E BST.E)))) (BST.N 11300 1 (BST.N 10565 4 (BST.N 6925 8 (BST.N 6924 5 (BST.N 6923 8 BST.E BST.E) BST.E) (BST.N 10564 1 BST.E BST.E)) (BST.N 10640 1 (BST.N 10629 4 (BST.N 10628 1 BST.E BST.E) BST.E) (BST.N 10644 4 BST.E BST.E))) (BST.N 11314 4 (BST.N 11308 4 (BST.N 11304 1 (BST.N 11302 4 BST.E BST.E) BST.E) (BST.N 11312 1 BST.E BST.E)) (BST.N 11336 1 (BST.N 11318 7 (BST.N 11316 4 BST.E BST.E) BST.E) (BST.N 11344 1 BST.E BST.E)))))
private def t11_9 : BST := BST.N 6678 5 t11_7 t11_8
private def t11_10 : BST := (BST.N 12952 4 (BST.N 12612 1 (BST.N 11526 4 (BST.N 11368 4 (BST.N 11360 1 (BST.N 11352 4 BST.E BST.E) BST.E) (BST.N 11525 4 (BST.N 11524 1 BST.E BST.E) BST.E)) (BST.N 11540 4 (BST.N 11538 4 (BST.N 11536 1 BST.E BST.E) BST.E) (BST.N 11542 7 BST.E BST.E))) (BST.N 12705 4 (BST.N 12642 4 (BST.N 12640 1 (BST.N 12614 4 BST.E BST.E) BST.E) (BST.N 12704 1 BST.E BST.E)) (BST.N 12944 1 (BST.N 12937 4 (BST.N 12936 1 BST.E BST.E) BST.E) (BST.N 12945 4 BST.E BST.E)))) (BST.N 13362 4 (BST.N 13348 1 (BST.N 13061 4 (BST.N 13060 1 (BST.N 12953 7 BST.E BST.E) BST.E) (BST.N 13062 4 BST.E BST.E)) (BST.N 13356 4 (BST.N 13352 1 (BST.N 13350 4 BST.E BST.E) BST.E) (BST.N 13360 1 BST.E BST.E))) (BST.N 13392 1 (BST.N 13384 1 (BST.N 13366 7 (BST.N 13364 4 BST.E BST.E) BST.E) (BST.N 13386 4 BST.E BST.E)) (BST.N 13402 7 (BST.N 13400 4 (BST.N 13394 4 BST.E BST.E) BST.E) (BST.N 13408 1 BST.E BST.E)))))
private def t11_11 : BST := (BST.N 20776 1 (BST.N 13840 1 (BST.N 13833 4 (BST.N 13829 4 (BST.N 13828 1 (BST.N 13416 4 BST.E BST.E) BST.E) (BST.N 13832 1 (BST.N 13830 4 BST.E BST.E) BST.E)) (BST.N 13836 4 (BST.N 13835 7 (BST.N 13834 4 BST.E BST.E) BST.E) (BST.N 13837 7 BST.E BST.E))) (BST.N 13846 7 (BST.N 13843 7 (BST.N 13842 4 (BST.N 13841 4 BST.E BST.E) BST.E) (BST.N 13844 4 BST.E BST.E)) (BST.N 13850 7 (BST.N 13849 7 (BST.N 13848 4 BST.E BST.E) BST.E) (BST.N 13851 10 BST.E BST.E)))) (BST.N 21256 1 (BST.N 20898 4 (BST.N 20874 4 (BST.N 20872 1 (BST.N 20777 4 BST.E BST.E) BST.E) (BST.N 20896 1 BST.E BST.E)) (BST.N 21128 1 (BST.N 21033 4 (BST.N 21032 1 BST.E BST.E) BST.E) (BST.N 21130 4 BST.E BST.E))) (BST.N 21281 4 (BST.N 21259 7 (BST.N 21258 4 (BST.N 21257 4 BST.E BST.E) BST.E) (BST.N 21280 1 BST.E BST.E)) (BST.N 22604 3 (BST.N 21289 7 (BST.N 21288 4 BST.E BST.E) BST.E) (BST.N 22616 3 BST.E BST.E)))))
private def t11_12 : BST := BST.N 13410 4 t11_10 t11_11
private def t11_13 : BST := BST.N 11345 4 t11_9 t11_12
private def t11_14 : BST := BST.N 3458 3 t11_6 t11_13
private def t11_15 : BST := (BST.N 25410 3 (BST.N 23073 3 (BST.N 23049 3 (BST.N 22690 3 (BST.N 22636 6 (BST.N 22632 3 BST.E BST.E) BST.E) (BST.N 22736 3 (BST.N 22704 3 BST.E BST.E) BST.E)) (BST.N 23052 3 (BST.N 23051 6 (BST.N 23050 3 BST.E BST.E) BST.E) (BST.N 23053 6 BST.E BST.E))) (BST.N 23084 6 (BST.N 23080 3 (BST.N 23077 6 (BST.N 23076 3 BST.E BST.E) BST.E) (BST.N 23081 6 BST.E BST.E)) (BST.N 25284 3 (BST.N 25228 3 (BST.N 23085 9 BST.E BST.E) BST.E) (BST.N 25409 3 BST.E BST.E)))) (BST.N 26125 6 (BST.N 25906 6 (BST.N 25890 3 (BST.N 25874 3 (BST.N 25411 6 BST.E BST.E) BST.E) (BST.N 25904 3 BST.E BST.E)) (BST.N 26123 6 (BST.N 26122 3 (BST.N 26121 3 BST.E BST.E) BST.E) (BST.N 26124 3 BST.E BST.E))) (BST.N 26724 3 (BST.N 26712 3 (BST.N 26705 3 (BST.N 26700 3 BST.E BST.E) BST.E) (BST.N 26721 3 BST.E BST.E)) (BST.N 26732 6 (BST.N 26728 3 (BST.N 26725 6 BST.E BST.E) BST.E) (BST.N 26772 3 BST.E BST.E)))))
private def t11_16 : BST := (BST.N 27686 6 (BST.N 27666 3 (BST.N 27658 3 (BST.N 26820 3 (BST.N 26804 6 (BST.N 26800 3 BST.E BST.E) BST.E) (BST.N 27657 3 (BST.N 26832 3 BST.E BST.E) BST.E)) (BST.N 27661 6 (BST.N 27660 3 (BST.N 27659 6 BST.E BST.E) BST.E) (BST.N 27665 3 BST.E BST.E))) (BST.N 27673 6 (BST.N 27670 6 (BST.N 27668 3 (BST.N 27667 6 BST.E BST.E) BST.E) (BST.N 27672 3 BST.E BST.E)) (BST.N 27682 3 (BST.N 27675 9 (BST.N 27674 6 BST.E BST.E) BST.E) (BST.N 27684 3 BST.E BST.E)))) (BST.N 35396 1 (BST.N 27700 6 (BST.N 27696 3 (BST.N 27692 6 (BST.N 27688 3 BST.E BST.E) BST.E) (BST.N 27698 6 BST.E BST.E)) (BST.N 35376 1 (BST.N 35364 1 (BST.N 27702 9 BST.E BST.E) BST.E) (BST.N 35380 4 BST.E BST.E))) (BST.N 35920 1 (BST.N 35428 4 (BST.N 35424 1 (BST.N 35408 1 BST.E BST.E) BST.E) (BST.N 35912 1 BST.E BST.E)) (BST.N 37962 3 (BST.N 37960 1 (BST.N 35928 4 BST.E BST.E) BST.E) (BST.N 37968 1 BST.E BST.E)))))
private def t11_17 : BST := BST.N 26788 3 t11_15 t11_16
private def t11_18 : BST := (BST.N 41555 6 (BST.N 38984 1 (BST.N 38082 3 (BST.N 38025 3 (BST.N 37978 6 (BST.N 37976 4 BST.E BST.E) BST.E) (BST.N 38027 6 (BST.N 38026 3 BST.E BST.E) BST.E)) (BST.N 38952 1 (BST.N 38090 6 (BST.N 38088 3 BST.E BST.E) BST.E) (BST.N 38960 1 BST.E BST.E))) (BST.N 41540 1 (BST.N 39008 1 (BST.N 39000 4 (BST.N 38992 1 BST.E BST.E) BST.E) (BST.N 39016 4 BST.E BST.E)) (BST.N 41553 3 (BST.N 41542 4 (BST.N 41541 4 BST.E BST.E) BST.E) (BST.N 41554 3 BST.E BST.E)))) (BST.N 42501 4 (BST.N 42065 3 (BST.N 41796 3 (BST.N 41793 3 (BST.N 41748 3 BST.E BST.E) BST.E) (BST.N 41797 6 BST.E BST.E)) (BST.N 42260 3 (BST.N 42067 6 (BST.N 42066 3 BST.E BST.E) BST.E) (BST.N 42500 1 BST.E BST.E))) (BST.N 42516 3 (BST.N 42514 3 (BST.N 42513 3 (BST.N 42502 4 BST.E BST.E) BST.E) (BST.N 42515 6 BST.E BST.E)) (BST.N 42561 4 (BST.N 42560 1 (BST.N 42518 6 BST.E BST.E) BST.E) (BST.N 42562 4 BST.E BST.E)))))
private def t11_19 : BST := (BST.N 46104 2 (BST.N 45264 2 (BST.N 45208 2 (BST.N 42578 6 (BST.N 42577 6 (BST.N 42576 3 BST.E BST.E) BST.E) (BST.N 45152 1 (BST.N 42579 9 BST.E BST.E) BST.E)) (BST.N 45233 5 (BST.N 45232 2 (BST.N 45209 5 BST.E BST.E) BST.E) (BST.N 45256 2 BST.E BST.E))) (BST.N 45473 5 (BST.N 45408 2 (BST.N 45380 2 (BST.N 45272 5 BST.E BST.E) BST.E) (BST.N 45472 2 BST.E BST.E)) (BST.N 46100 2 (BST.N 46099 5 (BST.N 46098 2 BST.E BST.E) BST.E) (BST.N 46102 5 BST.E BST.E)))) (BST.N 46168 5 (BST.N 46146 2 (BST.N 46107 8 (BST.N 46106 5 (BST.N 46105 5 BST.E BST.E) BST.E) (BST.N 46144 1 BST.E BST.E)) (BST.N 46160 2 (BST.N 46154 5 (BST.N 46152 2 BST.E BST.E) BST.E) (BST.N 46162 5 BST.E BST.E))) (BST.N 50820 2 (BST.N 50568 2 (BST.N 50456 2 (BST.N 46170 8 BST.E BST.E) BST.E) (BST.N 50818 2 BST.E BST.E)) (BST.N 51749 5 (BST.N 51748 2 (BST.N 50822 5 BST.E BST.E) BST.E) (BST.N 51780 2 BST.E BST.E)))))
private def t11_20 : BST := BST.N 42563 7 t11_18 t11_19
private def t11_21 : BST := BST.N 37970 3 t11_17 t11_20
private def t11_22 : BST := (BST.N 53456 2 (BST.N 52248 2 (BST.N 52236 3 (BST.N 51812 5 (BST.N 51809 5 (BST.N 51808 2 BST.E BST.E) BST.E) (BST.N 52234 3 (BST.N 51813 8 BST.E BST.E) BST.E)) (BST.N 52244 2 (BST.N 52243 5 (BST.N 52242 2 BST.E BST.E) BST.E) (BST.N 52246 5 BST.E BST.E))) (BST.N 53410 2 (BST.N 52251 8 (BST.N 52250 5 (BST.N 52249 5 BST.E BST.E) BST.E) (BST.N 53400 2 BST.E BST.E)) (BST.N 53448 2 (BST.N 53442 2 (BST.N 53424 2 BST.E BST.E) BST.E) (BST.N 53450 5 BST.E BST.E)))) (BST.N 55315 5 (BST.N 53600 2 (BST.N 53545 5 (BST.N 53544 2 (BST.N 53464 5 BST.E BST.E) BST.E) (BST.N 53576 2 BST.E BST.E)) (BST.N 53664 2 (BST.N 53640 2 (BST.N 53608 5 BST.E BST.E) BST.E) (BST.N 55314 2 BST.E BST.E))) (BST.N 55322 5 (BST.N 55320 2 (BST.N 55318 5 (BST.N 55316 2 BST.E BST.E) BST.E) (BST.N 55321 5 BST.E BST.E)) (BST.N 55331 5 (BST.N 55330 2 (BST.N 55323 8 BST.E BST.E) BST.E) (BST.N 55332 2 BST.E BST.E)))))
private def t11_23 : BST := (BST.N 70760 3 (BST.N 55350 8 (BST.N 55344 2 (BST.N 55337 5 (BST.N 55336 2 (BST.N 55334 5 BST.E BST.E) BST.E) (BST.N 55341 8 (BST.N 55340 5 BST.E BST.E) BST.E)) (BST.N 55347 8 (BST.N 55346 5 (BST.N 55345 5 BST.E BST.E) BST.E) (BST.N 55348 5 BST.E BST.E))) (BST.N 55384 5 (BST.N 55372 5 (BST.N 55368 2 (BST.N 55364 2 BST.E BST.E) BST.E) (BST.N 55376 2 BST.E BST.E)) (BST.N 55400 5 (BST.N 55396 5 (BST.N 55392 2 BST.E BST.E) BST.E) (BST.N 55404 8 BST.E BST.E)))) (BST.N 72218 6 (BST.N 71856 3 (BST.N 71825 3 (BST.N 70856 3 (BST.N 70793 3 BST.E BST.E) BST.E) (BST.N 71841 3 BST.E BST.E)) (BST.N 72210 3 (BST.N 72202 3 (BST.N 71857 6 BST.E BST.E) BST.E) (BST.N 72216 3 BST.E BST.E))) (BST.N 75937 3 (BST.N 75921 3 (BST.N 72240 3 (BST.N 72232 3 BST.E BST.E) BST.E) (BST.N 75924 2 BST.E BST.E)) (BST.N 75952 3 (BST.N 75941 5 (BST.N 75940 2 BST.E BST.E) BST.E) (BST.N 75953 6 BST.E BST.E)))))
private def t11_24 : BST := BST.N 55333 5 t11_22 t11_23
private def t11_25 : BST := (BST.N 84116 2 (BST.N 78032 3 (BST.N 76180 5 (BST.N 76054 5 (BST.N 76052 2 (BST.N 76050 2 BST.E BST.E) BST.E) (BST.N 76176 2 (BST.N 76164 2 BST.E BST.E) BST.E)) (BST.N 78000 3 (BST.N 77985 3 (BST.N 77969 3 BST.E BST.E) BST.E) (BST.N 78001 6 BST.E BST.E))) (BST.N 83110 5 (BST.N 83106 2 (BST.N 83084 3 (BST.N 83082 3 BST.E BST.E) BST.E) (BST.N 83108 2 BST.E BST.E)) (BST.N 83592 2 (BST.N 83586 2 (BST.N 83496 2 BST.E BST.E) BST.E) (BST.N 83594 5 BST.E BST.E)))) (BST.N 85005 6 (BST.N 84521 5 (BST.N 84134 5 (BST.N 84132 2 (BST.N 84130 2 BST.E BST.E) BST.E) (BST.N 84520 2 BST.E BST.E)) (BST.N 85003 6 (BST.N 85002 3 (BST.N 85001 3 BST.E BST.E) BST.E) (BST.N 85004 3 BST.E BST.E))) (BST.N 85036 5 (BST.N 85030 5 (BST.N 85028 2 (BST.N 85026 2 BST.E BST.E) BST.E) (BST.N 85032 2 BST.E BST.E)) (BST.N 85126 6 (BST.N 85124 3 (BST.N 85122 3 BST.E BST.E) BST.E) (BST.N 85152 2 BST.E BST.E)))))
private def t11_26 : BST := (BST.N 92205 7 (BST.N 90760 1 (BST.N 90464 1 (BST.N 90416 1 (BST.N 85158 8 (BST.N 85156 5 BST.E BST.E) BST.E) (BST.N 90418 4 BST.E BST.E)) (BST.N 90528 1 (BST.N 90512 1 (BST.N 90466 4 BST.E BST.E) BST.E) (BST.N 90544 4 BST.E BST.E))) (BST.N 92197 4 (BST.N 90946 4 (BST.N 90944 1 (BST.N 90816 1 BST.E BST.E) BST.E) (BST.N 92196 1 BST.E BST.E)) (BST.N 92201 4 (BST.N 92200 1 (BST.N 92198 4 BST.E BST.E) BST.E) (BST.N 92204 4 BST.E BST.E)))) (BST.N 92320 1 (BST.N 92212 4 (BST.N 92210 4 (BST.N 92209 4 (BST.N 92208 1 BST.E BST.E) BST.E) (BST.N 92211 7 BST.E BST.E)) (BST.N 92304 1 (BST.N 92292 2 (BST.N 92214 7 BST.E BST.E) BST.E) (BST.N 92308 4 BST.E BST.E))) (BST.N 100912 1 (BST.N 92340 7 (BST.N 92336 4 (BST.N 92324 4 BST.E BST.E) BST.E) (BST.N 100882 2 BST.E BST.E)) (BST.N 101636 1 (BST.N 101136 1 (BST.N 100913 4 BST.E BST.E) BST.E) (BST.N 101640 1 BST.E BST.E)))))
private def t11_27 : BST := BST.N 85154 5 t11_25 t11_26
private def t11_28 : BST := BST.N 75956 5 t11_24 t11_27
private def t11_29 : BST := BST.N 51781 5 t11_21 t11_28
private def t11_30 : BST := BST.N 22628 3 t11_14 t11_29
private def t11_31 : BST := (BST.N 104492 4 (BST.N 104466 2 (BST.N 103563 7 (BST.N 103560 1 (BST.N 103498 4 (BST.N 103496 1 BST.E BST.E) BST.E) (BST.N 103562 4 (BST.N 103561 4 BST.E BST.E) BST.E)) (BST.N 103624 4 (BST.N 103618 4 (BST.N 103616 1 BST.E BST.E) BST.E) (BST.N 103626 7 BST.E BST.E))) (BST.N 104484 1 (BST.N 104473 5 (BST.N 104472 2 (BST.N 104468 2 BST.E BST.E) BST.E) (BST.N 104474 5 BST.E BST.E)) (BST.N 104488 1 (BST.N 104486 4 (BST.N 104485 4 BST.E BST.E) BST.E) (BST.N 104489 4 BST.E BST.E)))) (BST.N 106848 1 (BST.N 104499 7 (BST.N 104497 4 (BST.N 104496 1 (BST.N 104493 7 BST.E BST.E) BST.E) (BST.N 104498 4 BST.E BST.E)) (BST.N 106800 1 (BST.N 104502 7 (BST.N 104500 4 BST.E BST.E) BST.E) (BST.N 106820 1 BST.E BST.E))) (BST.N 106928 4 (BST.N 106900 4 (BST.N 106896 1 (BST.N 106884 1 BST.E BST.E) BST.E) (BST.N 106912 1 BST.E BST.E)) (BST.N 107090 4 (BST.N 107089 4 (BST.N 107088 1 BST.E BST.E) BST.E) (BST.N 107091 7 BST.E BST.E)))))
private def t11_32 : BST := (BST.N 110660 1 (BST.N 110632 1 (BST.N 107280 1 (BST.N 107201 4 (BST.N 107200 1 (BST.N 107153 4 BST.E BST.E) BST.E) (BST.N 107217 7 (BST.N 107216 4 BST.E BST.E) BST.E)) (BST.N 110629 4 (BST.N 110628 1 (BST.N 107328 1 BST.E BST.E) BST.E) (BST.N 110630 4 BST.E BST.E))) (BST.N 110641 4 (BST.N 110637 7 (BST.N 110636 4 (BST.N 110633 4 BST.E BST.E) BST.E) (BST.N 110640 1 BST.E BST.E)) (BST.N 110644 4 (BST.N 110643 7 (BST.N 110642 4 BST.E BST.E) BST.E) (BST.N 110646 7 BST.E BST.E)))) (BST.N 110690 4 (BST.N 110672 1 (BST.N 110666 4 (BST.N 110664 1 (BST.N 110662 4 BST.E BST.E) BST.E) (BST.N 110668 4 BST.E BST.E)) (BST.N 110682 7 (BST.N 110680 4 (BST.N 110674 4 BST.E BST.E) BST.E) (BST.N 110688 1 BST.E BST.E))) (BST.N 110728 1 (BST.N 110696 4 (BST.N 110694 7 (BST.N 110692 4 BST.E BST.E) BST.E) (BST.N 110700 7 BST.E BST.E)) (BST.N 110737 4 (BST.N 110736 1 (BST.N 110729 4 BST.E BST.E) BST.E) (BST.N 110744 4 BST.E BST.E)))))
private def t11_33 : BST := BST.N 107152 1 t11_31 t11_32
private def t11_34 : BST := (BST.N 144432 2 (BST.N 141521 5 (BST.N 110792 4 (BST.N 110768 4 (BST.N 110753 4 (BST.N 110752 1 BST.E BST.E) BST.E) (BST.N 110784 1 (BST.N 110769 7 BST.E BST.E) BST.E)) (BST.N 140386 3 (BST.N 110808 7 (BST.N 110800 4 BST.E BST.E) BST.E) (BST.N 141520 2 BST.E BST.E))) (BST.N 143682 2 (BST.N 143650 2 (BST.N 141712 2 (BST.N 141586 2 BST.E BST.E) BST.E) (BST.N 143651 5 BST.E BST.E)) (BST.N 144404 2 (BST.N 143714 5 (BST.N 143712 2 BST.E BST.E) BST.E) (BST.N 144420 2 BST.E BST.E)))) (BST.N 151843 5 (BST.N 148644 3 (BST.N 144480 2 (BST.N 144464 2 (BST.N 144436 5 BST.E BST.E) BST.E) (BST.N 148642 3 BST.E BST.E)) (BST.N 149124 2 (BST.N 149028 2 (BST.N 148646 6 BST.E BST.E) BST.E) (BST.N 151842 2 BST.E BST.E))) (BST.N 151882 4 (BST.N 151874 2 (BST.N 151849 4 (BST.N 151848 1 BST.E BST.E) BST.E) (BST.N 151880 1 BST.E BST.E)) (BST.N 151912 4 (BST.N 151906 5 (BST.N 151904 2 BST.E BST.E) BST.E) (BST.N 152100 1 BST.E BST.E)))))
private def t11_35 : BST := (BST.N 166168 2 (BST.N 155938 2 (BST.N 152329 4 (BST.N 152108 4 (BST.N 152105 4 (BST.N 152104 1 BST.E BST.E) BST.E) (BST.N 152328 1 (BST.N 152109 7 BST.E BST.E) BST.E)) (BST.N 152360 4 (BST.N 152353 4 (BST.N 152352 1 BST.E BST.E) BST.E) (BST.N 152361 7 BST.E BST.E))) (BST.N 156001 5 (BST.N 155971 5 (BST.N 155970 2 (BST.N 155939 5 BST.E BST.E) BST.E) (BST.N 156000 2 BST.E BST.E)) (BST.N 156064 2 (BST.N 156003 8 (BST.N 156002 5 BST.E BST.E) BST.E) (BST.N 166164 2 BST.E BST.E)))) (BST.N 167188 4 (BST.N 166992 1 (BST.N 166216 1 (BST.N 166213 4 (BST.N 166212 1 BST.E BST.E) BST.E) (BST.N 166220 4 BST.E BST.E)) (BST.N 167173 4 (BST.N 167172 1 (BST.N 166993 4 BST.E BST.E) BST.E) (BST.N 167184 1 BST.E BST.E))) (BST.N 168268 4 (BST.N 168260 1 (BST.N 168233 4 (BST.N 168232 1 BST.E BST.E) BST.E) (BST.N 168264 1 BST.E BST.E)) (BST.N 170002 2 (BST.N 169042 4 (BST.N 169040 1 BST.E BST.E) BST.E) (BST.N 170003 5 BST.E BST.E)))))
private def t11_36 : BST := BST.N 152101 4 t11_34 t11_35
private def t11_37 : BST := BST.N 110745 7 t11_33 t11_36
private def t11_38 : BST := (BST.N 180833 3 (BST.N 170244 2 (BST.N 170052 1 (BST.N 170009 5 (BST.N 170008 2 (BST.N 170006 5 BST.E BST.E) BST.E) (BST.N 170011 8 (BST.N 170010 5 BST.E BST.E) BST.E)) (BST.N 170064 1 (BST.N 170060 4 (BST.N 170056 1 BST.E BST.E) BST.E) (BST.N 170072 4 BST.E BST.E))) (BST.N 170253 8 (BST.N 170249 5 (BST.N 170248 2 (BST.N 170245 5 BST.E BST.E) BST.E) (BST.N 170252 5 BST.E BST.E)) (BST.N 170312 4 (BST.N 170308 4 (BST.N 170304 1 BST.E BST.E) BST.E) (BST.N 170316 7 BST.E BST.E)))) (BST.N 181764 2 (BST.N 181057 3 (BST.N 180932 3 (BST.N 180837 6 (BST.N 180836 3 BST.E BST.E) BST.E) (BST.N 181025 3 BST.E BST.E)) (BST.N 181380 1 (BST.N 181089 6 (BST.N 181088 3 BST.E BST.E) BST.E) (BST.N 181382 4 BST.E BST.E))) (BST.N 184402 3 (BST.N 184394 3 (BST.N 181892 3 (BST.N 181765 5 BST.E BST.E) BST.E) (BST.N 184396 3 BST.E BST.E)) (BST.N 184418 3 (BST.N 184410 6 (BST.N 184408 3 BST.E BST.E) BST.E) (BST.N 184420 3 BST.E BST.E)))))
private def t11_39 : BST := (BST.N 206993 3 (BST.N 201764 1 (BST.N 184616 3 (BST.N 184584 1 (BST.N 184428 6 (BST.N 184424 3 BST.E BST.E) BST.E) (BST.N 184609 3 (BST.N 184585 4 BST.E BST.E) BST.E)) (BST.N 184672 3 (BST.N 184648 3 (BST.N 184617 6 BST.E BST.E) BST.E) (BST.N 184680 6 BST.E BST.E))) (BST.N 203289 6 (BST.N 203281 3 (BST.N 203273 3 (BST.N 201826 3 BST.E BST.E) BST.E) (BST.N 203288 3 BST.E BST.E)) (BST.N 205152 1 (BST.N 205126 4 (BST.N 205124 1 BST.E BST.E) BST.E) (BST.N 205154 4 BST.E BST.E)))) (BST.N 208932 1 (BST.N 207124 3 (BST.N 207110 4 (BST.N 207108 1 (BST.N 206996 3 BST.E BST.E) BST.E) (BST.N 207122 3 BST.E BST.E)) (BST.N 207248 3 (BST.N 207236 3 (BST.N 207126 6 BST.E BST.E) BST.E) (BST.N 207252 6 BST.E BST.E))) (BST.N 208945 4 (BST.N 208937 4 (BST.N 208936 1 (BST.N 208933 4 BST.E BST.E) BST.E) (BST.N 208944 1 BST.E BST.E)) (BST.N 208948 4 (BST.N 208947 7 (BST.N 208946 4 BST.E BST.E) BST.E) (BST.N 208970 3 BST.E BST.E)))))
private def t11_40 : BST := BST.N 184422 6 t11_38 t11_39
private def t11_41 : BST := (BST.N 221258 3 (BST.N 213601 3 (BST.N 208998 6 (BST.N 208986 6 (BST.N 208984 3 (BST.N 208978 3 BST.E BST.E) BST.E) (BST.N 208996 3 (BST.N 208994 3 BST.E BST.E) BST.E)) (BST.N 213140 2 (BST.N 209004 6 (BST.N 209000 3 BST.E BST.E) BST.E) (BST.N 213144 2 BST.E BST.E))) (BST.N 214182 6 (BST.N 214178 3 (BST.N 213856 3 (BST.N 213800 3 BST.E BST.E) BST.E) (BST.N 214180 3 BST.E BST.E)) (BST.N 214432 3 (BST.N 214402 3 (BST.N 214306 3 BST.E BST.E) BST.E) (BST.N 214434 6 BST.E BST.E)))) (BST.N 221284 3 (BST.N 221272 3 (BST.N 221266 3 (BST.N 221265 3 (BST.N 221260 3 BST.E BST.E) BST.E) (BST.N 221267 6 BST.E BST.E)) (BST.N 221282 3 (BST.N 221281 3 (BST.N 221274 6 BST.E BST.E) BST.E) (BST.N 221283 6 BST.E BST.E))) (BST.N 221324 3 (BST.N 221288 3 (BST.N 221286 6 (BST.N 221285 6 BST.E BST.E) BST.E) (BST.N 221292 6 BST.E BST.E)) (BST.N 221348 3 (BST.N 221336 3 (BST.N 221332 3 BST.E BST.E) BST.E) (BST.N 221360 3 BST.E BST.E)))))
private def t11_42 : BST := (BST.N 283042 4 (BST.N 221536 3 (BST.N 221458 3 (BST.N 221388 6 (BST.N 221384 3 (BST.N 221380 3 BST.E BST.E) BST.E) (BST.N 221400 6 (BST.N 221392 3 BST.E BST.E) BST.E)) (BST.N 221490 6 (BST.N 221488 3 (BST.N 221474 3 BST.E BST.E) BST.E) (BST.N 221506 3 BST.E BST.E))) (BST.N 271434 3 (BST.N 221600 3 (BST.N 221584 3 (BST.N 221538 6 BST.E BST.E) BST.E) (BST.N 221616 6 BST.E BST.E)) (BST.N 280772 2 (BST.N 271464 3 (BST.N 271458 3 BST.E BST.E) BST.E) (BST.N 283040 1 BST.E BST.E)))) (BST.N 288840 1 (BST.N 287364 1 (BST.N 287300 1 (BST.N 283424 1 (BST.N 283172 1 BST.E BST.E) BST.E) (BST.N 287302 4 BST.E BST.E)) (BST.N 288808 1 (BST.N 287428 4 (BST.N 287424 1 BST.E BST.E) BST.E) (BST.N 288809 4 BST.E BST.E))) (BST.N 288960 1 (BST.N 288872 4 (BST.N 288865 4 (BST.N 288864 1 BST.E BST.E) BST.E) (BST.N 288928 1 BST.E BST.E)) (BST.N 296528 2 (BST.N 296514 2 (BST.N 296466 2 BST.E BST.E) BST.E) (BST.N 296530 5 BST.E BST.E)))))
private def t11_43 : BST := BST.N 221364 6 t11_41 t11_42
private def t11_44 : BST := BST.N 208972 3 t11_40 t11_43
private def t11_45 : BST := BST.N 170004 2 t11_37 t11_44
private def t11_46 : BST := (BST.N 304216 3 (BST.N 303748 1 (BST.N 298248 1 (BST.N 297292 5 (BST.N 297288 2 (BST.N 297285 5 BST.E BST.E) BST.E) (BST.N 298056 1 (BST.N 297508 1 BST.E BST.E) BST.E)) (BST.N 303686 4 (BST.N 303684 1 (BST.N 298249 4 BST.E BST.E) BST.E) (BST.N 303698 3 BST.E BST.E))) (BST.N 304200 1 (BST.N 303812 4 (BST.N 303808 1 (BST.N 303764 3 BST.E BST.E) BST.E) (BST.N 303824 3 BST.E BST.E)) (BST.N 304210 3 (BST.N 304209 3 (BST.N 304202 4 BST.E BST.E) BST.E) (BST.N 304211 6 BST.E BST.E)))) (BST.N 311942 4 (BST.N 304720 3 (BST.N 304704 1 (BST.N 304658 3 (BST.N 304218 6 BST.E BST.E) BST.E) (BST.N 304706 4 BST.E BST.E)) (BST.N 311878 4 (BST.N 311876 1 (BST.N 304722 6 BST.E BST.E) BST.E) (BST.N 311940 1 BST.E BST.E))) (BST.N 312128 1 (BST.N 312004 4 (BST.N 312002 4 (BST.N 312000 1 BST.E BST.E) BST.E) (BST.N 312006 7 BST.E BST.E)) (BST.N 332328 1 (BST.N 330118 4 (BST.N 330116 1 BST.E BST.E) BST.E) (BST.N 332336 1 BST.E BST.E)))))
private def t11_47 : BST := (BST.N 340018 4 (BST.N 338085 6 (BST.N 334376 3 (BST.N 333986 3 (BST.N 333985 3 (BST.N 332440 3 BST.E BST.E) BST.E) (BST.N 334346 3 (BST.N 333987 6 BST.E BST.E) BST.E)) (BST.N 338081 3 (BST.N 336536 3 (BST.N 336466 3 BST.E BST.E) BST.E) (BST.N 338084 3 BST.E BST.E))) (BST.N 340009 4 (BST.N 340006 4 (BST.N 340005 4 (BST.N 340004 1 BST.E BST.E) BST.E) (BST.N 340008 1 BST.E BST.E)) (BST.N 340016 1 (BST.N 340013 7 (BST.N 340012 4 BST.E BST.E) BST.E) (BST.N 340017 4 BST.E BST.E)))) (BST.N 340145 6 (BST.N 340113 3 (BST.N 340022 7 (BST.N 340020 4 (BST.N 340019 7 BST.E BST.E) BST.E) (BST.N 340105 3 BST.E BST.E)) (BST.N 340129 3 (BST.N 340121 6 (BST.N 340120 3 BST.E BST.E) BST.E) (BST.N 340144 3 BST.E BST.E))) (BST.N 340504 4 (BST.N 340496 1 (BST.N 340490 4 (BST.N 340488 1 BST.E BST.E) BST.E) (BST.N 340498 4 BST.E BST.E)) (BST.N 340624 3 (BST.N 340616 3 (BST.N 340506 7 BST.E BST.E) BST.E) (BST.N 340632 6 BST.E BST.E)))))
private def t11_48 : BST := BST.N 332426 3 t11_46 t11_47
private def t11_49 : BST := (BST.N 368804 2 (BST.N 363529 4 (BST.N 362114 2 (BST.N 361674 5 (BST.N 361672 2 (BST.N 361667 5 BST.E BST.E) BST.E) (BST.N 362050 2 (BST.N 361864 2 BST.E BST.E) BST.E)) (BST.N 362764 3 (BST.N 362178 5 (BST.N 362176 2 BST.E BST.E) BST.E) (BST.N 363528 1 BST.E BST.E))) (BST.N 368716 3 (BST.N 363784 2 (BST.N 363531 7 (BST.N 363530 4 BST.E BST.E) BST.E) (BST.N 368714 3 BST.E BST.E)) (BST.N 368792 2 (BST.N 368788 2 (BST.N 368777 3 BST.E BST.E) BST.E) (BST.N 368793 5 BST.E BST.E)))) (BST.N 368849 5 (BST.N 368836 2 (BST.N 368817 5 (BST.N 368816 2 (BST.N 368805 5 BST.E BST.E) BST.E) (BST.N 368820 5 BST.E BST.E)) (BST.N 368844 5 (BST.N 368840 2 (BST.N 368837 5 BST.E BST.E) BST.E) (BST.N 368848 2 BST.E BST.E))) (BST.N 369234 5 (BST.N 369218 2 (BST.N 369170 3 (BST.N 368856 5 BST.E BST.E) BST.E) (BST.N 369232 2 BST.E BST.E)) (BST.N 369360 5 (BST.N 369344 2 (BST.N 369296 2 BST.E BST.E) BST.E) (BST.N 394321 3 BST.E BST.E)))))
private def t11_50 : BST := (BST.N 406547 5 (BST.N 394625 3 (BST.N 394435 6 (BST.N 394402 3 (BST.N 394338 3 (BST.N 394323 6 BST.E BST.E) BST.E) (BST.N 394434 3 (BST.N 394433 3 BST.E BST.E) BST.E)) (BST.N 394544 3 (BST.N 394530 3 (BST.N 394514 3 BST.E BST.E) BST.E) (BST.N 394546 6 BST.E BST.E))) (BST.N 402530 3 (BST.N 394656 3 (BST.N 394627 6 (BST.N 394626 3 BST.E BST.E) BST.E) (BST.N 394658 6 BST.E BST.E)) (BST.N 403653 5 (BST.N 403652 2 (BST.N 403532 3 BST.E BST.E) BST.E) (BST.N 406546 2 BST.E BST.E)))) (BST.N 414220 3 (BST.N 410308 3 (BST.N 406578 5 (BST.N 406576 2 (BST.N 406562 2 BST.E BST.E) BST.E) (BST.N 410252 3 BST.E BST.E)) (BST.N 413992 2 (BST.N 413987 5 (BST.N 413986 2 BST.E BST.E) BST.E) (BST.N 413993 5 BST.E BST.E))) (BST.N 414496 2 (BST.N 414252 5 (BST.N 414248 2 (BST.N 414244 2 BST.E BST.E) BST.E) (BST.N 414472 2 BST.E BST.E)) (BST.N 417873 3 (BST.N 417866 3 (BST.N 414504 5 BST.E BST.E) BST.E) (BST.N 417874 3 BST.E BST.E)))))
private def t11_51 : BST := BST.N 394322 3 t11_49 t11_50
private def t11_52 : BST := BST.N 361666 2 t11_48 t11_51
private def t11_53 : BST := (BST.N 426596 3 (BST.N 417968 2 (BST.N 417894 6 (BST.N 417891 6 (BST.N 417890 3 (BST.N 417889 3 BST.E BST.E) BST.E) (BST.N 417893 6 (BST.N 417892 3 BST.E BST.E) BST.E)) (BST.N 417944 2 (BST.N 417940 2 (BST.N 417896 3 BST.E BST.E) BST.E) (BST.N 417956 2 BST.E BST.E))) (BST.N 418000 2 (BST.N 417992 2 (BST.N 417988 2 (BST.N 417972 5 BST.E BST.E) BST.E) (BST.N 417996 5 BST.E BST.E)) (BST.N 426281 4 (BST.N 426280 1 (BST.N 418008 5 BST.E BST.E) BST.E) (BST.N 426288 1 BST.E BST.E)))) (BST.N 427712 2 (BST.N 427091 7 (BST.N 427089 4 (BST.N 427088 1 (BST.N 426644 3 BST.E BST.E) BST.E) (BST.N 427090 4 BST.E BST.E)) (BST.N 427203 6 (BST.N 427202 3 (BST.N 427201 3 BST.E BST.E) BST.E) (BST.N 427600 3 BST.E BST.E))) (BST.N 428612 2 (BST.N 428360 2 (BST.N 428357 5 (BST.N 428356 2 BST.E BST.E) BST.E) (BST.N 428364 5 BST.E BST.E)) (BST.N 428868 5 (BST.N 428864 2 (BST.N 428804 2 BST.E BST.E) BST.E) (BST.N 442516 2 BST.E BST.E)))))
private def t11_54 : BST := (BST.N 442728 5 (BST.N 442572 5 (BST.N 442562 2 (BST.N 442534 5 (BST.N 442532 2 (BST.N 442530 2 BST.E BST.E) BST.E) (BST.N 442548 5 (BST.N 442544 2 BST.E BST.E) BST.E)) (BST.N 442568 2 (BST.N 442566 5 (BST.N 442564 2 BST.E BST.E) BST.E) (BST.N 442570 5 BST.E BST.E))) (BST.N 442665 5 (BST.N 442648 2 (BST.N 442584 5 (BST.N 442576 2 BST.E BST.E) BST.E) (BST.N 442664 2 BST.E BST.E)) (BST.N 442720 2 (BST.N 442696 2 (BST.N 442672 2 BST.E BST.E) BST.E) (BST.N 442721 5 BST.E BST.E)))) (BST.N 443012 2 (BST.N 442800 5 (BST.N 442776 5 (BST.N 442768 2 (BST.N 442760 2 BST.E BST.E) BST.E) (BST.N 442784 2 BST.E BST.E)) (BST.N 442976 2 (BST.N 442948 2 (BST.N 442916 2 BST.E BST.E) BST.E) (BST.N 442980 5 BST.E BST.E))) (BST.N 443232 5 (BST.N 443168 2 (BST.N 443076 5 (BST.N 443072 2 BST.E BST.E) BST.E) (BST.N 443200 2 BST.E BST.E)) (BST.N 529035 6 (BST.N 529034 3 (BST.N 529033 3 BST.E BST.E) BST.E) (BST.N 529041 3 BST.E BST.E)))))
private def t11_55 : BST := BST.N 442520 2 t11_53 t11_54
private def t11_56 : BST := (BST.N 549924 1 (BST.N 534628 3 (BST.N 533314 3 (BST.N 529162 3 (BST.N 529161 3 (BST.N 529049 6 BST.E BST.E) BST.E) (BST.N 533313 3 (BST.N 529163 6 BST.E BST.E) BST.E)) (BST.N 533317 6 (BST.N 533316 3 (BST.N 533315 6 BST.E BST.E) BST.E) (BST.N 533318 6 BST.E BST.E))) (BST.N 542868 3 (BST.N 537346 2 (BST.N 536898 2 (BST.N 534852 3 BST.E BST.E) BST.E) (BST.N 537347 5 BST.E BST.E)) (BST.N 545160 1 (BST.N 542928 2 (BST.N 542916 2 BST.E BST.E) BST.E) (BST.N 546960 1 BST.E BST.E)))) (BST.N 562313 4 (BST.N 561545 4 (BST.N 550176 1 (BST.N 549932 4 (BST.N 549928 1 BST.E BST.E) BST.E) (BST.N 561544 1 BST.E BST.E)) (BST.N 562264 4 (BST.N 562256 1 (BST.N 562248 1 BST.E BST.E) BST.E) (BST.N 562312 1 BST.E BST.E))) (BST.N 566085 6 (BST.N 566081 3 (BST.N 562376 4 (BST.N 562368 1 BST.E BST.E) BST.E) (BST.N 566084 3 BST.E BST.E)) (BST.N 574604 3 (BST.N 570377 3 (BST.N 566849 3 BST.E BST.E) BST.E) (BST.N 574729 3 BST.E BST.E)))))
private def t11_57 : BST := (BST.N 596497 3 (BST.N 593060 4 (BST.N 577744 3 (BST.N 577688 3 (BST.N 577674 3 (BST.N 577618 3 BST.E BST.E) BST.E) (BST.N 577730 3 BST.E BST.E)) (BST.N 593029 4 (BST.N 593028 1 (BST.N 592932 1 BST.E BST.E) BST.E) (BST.N 593056 1 BST.E BST.E))) (BST.N 594576 1 (BST.N 594570 4 (BST.N 594569 4 (BST.N 594568 1 BST.E BST.E) BST.E) (BST.N 594571 7 BST.E BST.E)) (BST.N 594585 7 (BST.N 594584 4 (BST.N 594577 4 BST.E BST.E) BST.E) (BST.N 596113 3 BST.E BST.E)))) (BST.N 608420 2 (BST.N 607528 2 (BST.N 607372 3 (BST.N 596499 6 (BST.N 596498 3 BST.E BST.E) BST.E) (BST.N 607396 2 BST.E BST.E)) (BST.N 608404 3 (BST.N 607648 2 (BST.N 607624 3 BST.E BST.E) BST.E) (BST.N 608418 2 BST.E BST.E))) (BST.N 609412 3 (BST.N 608436 5 (BST.N 608432 2 (BST.N 608422 5 BST.E BST.E) BST.E) (BST.N 609316 2 BST.E BST.E)) (BST.N 623753 3 (BST.N 609444 5 (BST.N 609440 2 BST.E BST.E) BST.E) (BST.N 623756 3 BST.E BST.E)))))
private def t11_58 : BST := BST.N 574856 3 t11_56 t11_57
private def t11_59 : BST := BST.N 529048 3 t11_55 t11_58
private def t11_60 : BST := BST.N 417875 6 t11_52 t11_59
private def t11_61 : BST := BST.N 297284 2 t11_45 t11_60
private def t11_62 : BST := BST.N 101644 4 t11_30 t11_61
private def t11_63 : BST := (BST.N 667970 2 (BST.N 656024 3 (BST.N 656009 3 (BST.N 624008 3 (BST.N 624004 3 (BST.N 623884 3 BST.E BST.E) BST.E) (BST.N 624257 3 (BST.N 624012 6 BST.E BST.E) BST.E)) (BST.N 656017 3 (BST.N 656013 6 (BST.N 656012 3 BST.E BST.E) BST.E) (BST.N 656020 3 BST.E BST.E))) (BST.N 664657 3 (BST.N 660236 3 (BST.N 660233 3 (BST.N 656025 6 BST.E BST.E) BST.E) (BST.N 660237 6 BST.E BST.E)) (BST.N 665924 2 (BST.N 664880 2 (BST.N 664852 2 BST.E BST.E) BST.E) (BST.N 666884 2 BST.E BST.E)))) (BST.N 672152 4 (BST.N 671892 2 (BST.N 668692 2 (BST.N 667974 5 (BST.N 667972 2 BST.E BST.E) BST.E) (BST.N 668752 2 BST.E BST.E)) (BST.N 672138 4 (BST.N 672136 1 (BST.N 671896 2 BST.E BST.E) BST.E) (BST.N 672144 1 BST.E BST.E))) (BST.N 676168 2 (BST.N 673184 2 (BST.N 673072 2 (BST.N 672932 3 BST.E BST.E) BST.E) (BST.N 676162 2 BST.E BST.E)) (BST.N 680012 3 (BST.N 680010 3 (BST.N 676170 5 BST.E BST.E) BST.E) (BST.N 680017 3 BST.E BST.E)))))
private def t11_64 : BST := (BST.N 680290 5 (BST.N 680044 6 (BST.N 680035 6 (BST.N 680026 6 (BST.N 680024 3 (BST.N 680019 6 BST.E BST.E) BST.E) (BST.N 680034 3 (BST.N 680033 3 BST.E BST.E) BST.E)) (BST.N 680038 6 (BST.N 680037 6 (BST.N 680036 3 BST.E BST.E) BST.E) (BST.N 680040 3 BST.E BST.E))) (BST.N 680242 5 (BST.N 680227 5 (BST.N 680226 2 (BST.N 680210 2 BST.E BST.E) BST.E) (BST.N 680240 2 BST.E BST.E)) (BST.N 680288 2 (BST.N 680259 5 (BST.N 680258 2 BST.E BST.E) BST.E) (BST.N 680289 5 BST.E BST.E)))) (BST.N 681264 5 (BST.N 681008 3 (BST.N 680980 3 (BST.N 680977 3 (BST.N 680291 8 BST.E BST.E) BST.E) (BST.N 680996 3 BST.E BST.E)) (BST.N 681232 2 (BST.N 681217 3 (BST.N 681012 6 BST.E BST.E) BST.E) (BST.N 681248 2 BST.E BST.E))) (BST.N 723728 1 (BST.N 723344 1 (BST.N 723334 4 (BST.N 723332 1 BST.E BST.E) BST.E) (BST.N 723348 4 BST.E BST.E)) (BST.N 724228 1 (BST.N 724101 4 (BST.N 724100 1 BST.E BST.E) BST.E) (BST.N 724352 1 BST.E BST.E)))))
private def t11_65 : BST := BST.N 680018 3 t11_63 t11_64
private def t11_66 : BST := (BST.N 737672 1 (BST.N 737432 2 (BST.N 727060 3 (BST.N 727057 3 (BST.N 725529 5 (BST.N 725528 2 BST.E BST.E) BST.E) (BST.N 727059 6 (BST.N 727058 3 BST.E BST.E) BST.E)) (BST.N 727569 4 (BST.N 727568 1 (BST.N 727062 6 BST.E BST.E) BST.E) (BST.N 737428 2 BST.E BST.E))) (BST.N 737608 1 (BST.N 737584 1 (BST.N 737576 1 (BST.N 737554 2 BST.E BST.E) BST.E) (BST.N 737586 4 BST.E BST.E)) (BST.N 737634 4 (BST.N 737632 1 (BST.N 737610 4 BST.E BST.E) BST.E) (BST.N 737640 4 BST.E BST.E)))) (BST.N 738468 4 (BST.N 737698 4 (BST.N 737688 4 (BST.N 737680 1 (BST.N 737674 4 BST.E BST.E) BST.E) (BST.N 737696 1 BST.E BST.E)) (BST.N 738436 1 (BST.N 738340 2 (BST.N 737712 4 BST.E BST.E) BST.E) (BST.N 738464 1 BST.E BST.E))) (BST.N 788643 5 (BST.N 738720 4 (BST.N 738688 1 (BST.N 738592 1 BST.E BST.E) BST.E) (BST.N 788642 2 BST.E BST.E)) (BST.N 788646 5 (BST.N 788645 5 (BST.N 788644 2 BST.E BST.E) BST.E) (BST.N 788676 2 BST.E BST.E)))))
private def t11_67 : BST := (BST.N 791192 3 (BST.N 789092 5 (BST.N 788869 5 (BST.N 788866 2 (BST.N 788805 5 (BST.N 788804 2 BST.E BST.E) BST.E) (BST.N 788868 2 (BST.N 788867 5 BST.E BST.E) BST.E)) (BST.N 789060 2 (BST.N 789028 2 (BST.N 788870 5 BST.E BST.E) BST.E) (BST.N 789088 2 BST.E BST.E))) (BST.N 789316 5 (BST.N 789254 5 (BST.N 789252 2 (BST.N 789250 2 BST.E BST.E) BST.E) (BST.N 789312 2 BST.E BST.E)) (BST.N 789696 1 (BST.N 789664 1 (BST.N 789600 1 BST.E BST.E) BST.E) (BST.N 789888 1 BST.E BST.E)))) (BST.N 807304 1 (BST.N 796772 3 (BST.N 792200 3 (BST.N 792088 3 (BST.N 791689 3 BST.E BST.E) BST.E) (BST.N 795752 3 BST.E BST.E)) (BST.N 805060 2 (BST.N 799753 3 (BST.N 797792 3 BST.E BST.E) BST.E) (BST.N 807064 2 BST.E BST.E))) (BST.N 813124 1 (BST.N 813093 4 (BST.N 813092 1 (BST.N 807306 4 BST.E BST.E) BST.E) (BST.N 813094 4 BST.E BST.E)) (BST.N 813153 4 (BST.N 813152 1 (BST.N 813125 4 BST.E BST.E) BST.E) (BST.N 813156 4 BST.E BST.E)))))
private def t11_68 : BST := BST.N 788677 5 t11_66 t11_67
private def t11_69 : BST := BST.N 724356 4 t11_65 t11_68
private def t11_70 : BST := (BST.N 828425 3 (BST.N 820616 2 (BST.N 819856 1 (BST.N 819764 4 (BST.N 819760 1 (BST.N 819748 1 BST.E BST.E) BST.E) (BST.N 819846 4 (BST.N 819844 1 BST.E BST.E) BST.E)) (BST.N 820361 4 (BST.N 820360 1 (BST.N 819860 4 BST.E BST.E) BST.E) (BST.N 820504 2 BST.E BST.E))) (BST.N 827433 4 (BST.N 820864 1 (BST.N 820752 1 (BST.N 820617 5 BST.E BST.E) BST.E) (BST.N 827432 1 BST.E BST.E)) (BST.N 827984 1 (BST.N 827974 4 (BST.N 827972 1 BST.E BST.E) BST.E) (BST.N 827986 4 BST.E BST.E)))) (BST.N 835732 2 (BST.N 828497 4 (BST.N 828488 1 (BST.N 828441 5 (BST.N 828440 2 BST.E BST.E) BST.E) (BST.N 828496 1 BST.E BST.E)) (BST.N 828992 1 (BST.N 828944 1 (BST.N 828504 4 BST.E BST.E) BST.E) (BST.N 829008 4 BST.E BST.E))) (BST.N 835780 2 (BST.N 835750 5 (BST.N 835748 2 (BST.N 835746 2 BST.E BST.E) BST.E) (BST.N 835778 2 BST.E BST.E)) (BST.N 835786 5 (BST.N 835784 2 (BST.N 835782 5 BST.E BST.E) BST.E) (BST.N 835788 5 BST.E BST.E)))))
private def t11_71 : BST := (BST.N 854182 6 (BST.N 836000 1 (BST.N 835937 4 (BST.N 835888 1 (BST.N 835881 4 (BST.N 835880 1 BST.E BST.E) BST.E) (BST.N 835936 1 (BST.N 835912 1 BST.E BST.E) BST.E)) (BST.N 835984 1 (BST.N 835976 1 (BST.N 835944 4 BST.E BST.E) BST.E) (BST.N 835992 4 BST.E BST.E))) (BST.N 854177 3 (BST.N 853192 2 (BST.N 852562 3 (BST.N 836016 4 BST.E BST.E) BST.E) (BST.N 853288 2 BST.E BST.E)) (BST.N 854180 3 (BST.N 854179 6 (BST.N 854178 3 BST.E BST.E) BST.E) (BST.N 854181 6 BST.E BST.E)))) (BST.N 857224 1 (BST.N 855424 1 (BST.N 854406 5 (BST.N 854404 2 (BST.N 854402 2 BST.E BST.E) BST.E) (BST.N 855200 2 BST.E BST.E)) (BST.N 856720 1 (BST.N 856714 4 (BST.N 856712 1 BST.E BST.E) BST.E) (BST.N 856728 4 BST.E BST.E))) (BST.N 885032 1 (BST.N 857728 1 (BST.N 857608 1 (BST.N 857225 4 BST.E BST.E) BST.E) (BST.N 857736 4 BST.E BST.E)) (BST.N 885064 1 (BST.N 885060 1 (BST.N 885040 1 BST.E BST.E) BST.E) (BST.N 885068 4 BST.E BST.E)))))
private def t11_72 : BST := BST.N 835792 2 t11_70 t11_71
private def t11_73 : BST := (BST.N 885568 1 (BST.N 885328 1 (BST.N 885140 4 (BST.N 885128 1 (BST.N 885124 1 (BST.N 885096 4 BST.E BST.E) BST.E) (BST.N 885136 1 (BST.N 885132 4 BST.E BST.E) BST.E)) (BST.N 885168 4 (BST.N 885152 1 (BST.N 885144 4 BST.E BST.E) BST.E) (BST.N 885296 1 BST.E BST.E))) (BST.N 885442 4 (BST.N 885392 1 (BST.N 885344 1 (BST.N 885330 4 BST.E BST.E) BST.E) (BST.N 885440 1 BST.E BST.E)) (BST.N 885536 1 (BST.N 885520 1 (BST.N 885456 4 BST.E BST.E) BST.E) (BST.N 885552 4 BST.E BST.E)))) (BST.N 886152 4 (BST.N 885952 1 (BST.N 885896 1 (BST.N 885832 1 (BST.N 885600 4 BST.E BST.E) BST.E) (BST.N 885897 4 BST.E BST.E)) (BST.N 886024 1 (BST.N 885960 4 (BST.N 885953 4 BST.E BST.E) BST.E) (BST.N 886144 1 BST.E BST.E))) (BST.N 1053794 3 (BST.N 886464 4 (BST.N 886400 1 (BST.N 886336 1 BST.E BST.E) BST.E) (BST.N 1053770 3 BST.E BST.E)) (BST.N 1053858 3 (BST.N 1053834 3 (BST.N 1053800 3 BST.E BST.E) BST.E) (BST.N 1053890 3 BST.E BST.E)))))
private def t11_74 : BST := (BST.N 1074694 4 (BST.N 1066626 2 (BST.N 1058096 2 (BST.N 1058068 2 (BST.N 1058066 2 (BST.N 1053898 6 BST.E BST.E) BST.E) (BST.N 1058082 2 (BST.N 1058070 5 BST.E BST.E) BST.E)) (BST.N 1058324 2 (BST.N 1058322 2 (BST.N 1058098 5 BST.E BST.E) BST.E) (BST.N 1058326 5 BST.E BST.E))) (BST.N 1066636 5 (BST.N 1066632 2 (BST.N 1066630 5 (BST.N 1066628 2 BST.E BST.E) BST.E) (BST.N 1066634 5 BST.E BST.E)) (BST.N 1073796 1 (BST.N 1069704 2 (BST.N 1069256 2 BST.E BST.E) BST.E) (BST.N 1074692 1 BST.E BST.E)))) (BST.N 1085857 4 (BST.N 1085736 2 (BST.N 1083984 2 (BST.N 1083952 2 (BST.N 1083922 2 BST.E BST.E) BST.E) (BST.N 1084000 2 BST.E BST.E)) (BST.N 1085833 4 (BST.N 1085832 1 (BST.N 1085737 5 BST.E BST.E) BST.E) (BST.N 1085856 1 BST.E BST.E))) (BST.N 1093921 3 (BST.N 1087584 1 (BST.N 1087560 1 (BST.N 1087528 1 BST.E BST.E) BST.E) (BST.N 1087592 4 BST.E BST.E)) (BST.N 1100353 3 (BST.N 1099864 3 (BST.N 1099857 3 BST.E BST.E) BST.E) (BST.N 1116434 2 BST.E BST.E)))))
private def t11_75 : BST := BST.N 1053896 3 t11_73 t11_74
private def t11_76 : BST := BST.N 885088 1 t11_72 t11_75
private def t11_77 : BST := BST.N 813157 7 t11_69 t11_76
private def t11_78 : BST := (BST.N 1149712 2 (BST.N 1132168 2 (BST.N 1124528 3 (BST.N 1123090 3 (BST.N 1122953 3 (BST.N 1116442 5 BST.E BST.E) BST.E) (BST.N 1124513 3 (BST.N 1124497 3 BST.E BST.E) BST.E)) (BST.N 1124752 3 (BST.N 1124626 3 (BST.N 1124529 6 BST.E BST.E) BST.E) (BST.N 1132162 2 BST.E BST.E))) (BST.N 1140770 2 (BST.N 1140754 2 (BST.N 1133698 2 (BST.N 1132170 5 BST.E BST.E) BST.E) (BST.N 1140755 5 BST.E BST.E)) (BST.N 1149459 5 (BST.N 1149458 2 (BST.N 1149208 2 BST.E BST.E) BST.E) (BST.N 1149488 2 BST.E BST.E)))) (BST.N 1180866 2 (BST.N 1155460 2 (BST.N 1155348 2 (BST.N 1155237 5 (BST.N 1155236 2 BST.E BST.E) BST.E) (BST.N 1155376 2 BST.E BST.E)) (BST.N 1180836 2 (BST.N 1180834 2 (BST.N 1155488 2 BST.E BST.E) BST.E) (BST.N 1180838 5 BST.E BST.E))) (BST.N 1186059 6 (BST.N 1186057 3 (BST.N 1182912 1 (BST.N 1182800 1 BST.E BST.E) BST.E) (BST.N 1186058 3 BST.E BST.E)) (BST.N 1189140 3 (BST.N 1189138 3 (BST.N 1186120 3 BST.E BST.E) BST.E) (BST.N 1189142 6 BST.E BST.E)))))
private def t11_79 : BST := (BST.N 1216864 1 (BST.N 1215056 2 (BST.N 1192994 2 (BST.N 1191170 2 (BST.N 1189170 6 (BST.N 1189168 3 BST.E BST.E) BST.E) (BST.N 1192227 5 (BST.N 1192226 2 BST.E BST.E) BST.E)) (BST.N 1214744 2 (BST.N 1192998 5 (BST.N 1192996 2 BST.E BST.E) BST.E) (BST.N 1214792 1 BST.E BST.E))) (BST.N 1216808 2 (BST.N 1215296 1 (BST.N 1215248 2 (BST.N 1215057 4 BST.E BST.E) BST.E) (BST.N 1215297 4 BST.E BST.E)) (BST.N 1216840 1 (BST.N 1216836 1 (BST.N 1216809 5 BST.E BST.E) BST.E) (BST.N 1216844 4 BST.E BST.E)))) (BST.N 1245841 3 (BST.N 1218880 1 (BST.N 1218824 2 (BST.N 1218632 1 (BST.N 1216872 4 BST.E BST.E) BST.E) (BST.N 1218825 5 BST.E BST.E)) (BST.N 1245793 3 (BST.N 1245777 3 (BST.N 1218888 4 BST.E BST.E) BST.E) (BST.N 1245833 3 BST.E BST.E))) (BST.N 1245905 6 (BST.N 1245889 3 (BST.N 1245849 6 (BST.N 1245848 3 BST.E BST.E) BST.E) (BST.N 1245904 3 BST.E BST.E)) (BST.N 1246000 3 (BST.N 1245992 3 (BST.N 1245976 3 BST.E BST.E) BST.E) (BST.N 1246048 3 BST.E BST.E)))))
private def t11_80 : BST := BST.N 1189154 3 t11_78 t11_79
private def t11_81 : BST := (BST.N 1255682 2 (BST.N 1253513 3 (BST.N 1247769 5 (BST.N 1247618 2 (BST.N 1247514 5 (BST.N 1247512 2 BST.E BST.E) BST.E) (BST.N 1247768 2 (BST.N 1247632 2 BST.E BST.E) BST.E)) (BST.N 1248024 5 (BST.N 1248016 2 (BST.N 1248008 2 BST.E BST.E) BST.E) (BST.N 1248514 2 BST.E BST.E))) (BST.N 1253541 6 (BST.N 1253537 3 (BST.N 1253517 6 (BST.N 1253516 3 BST.E BST.E) BST.E) (BST.N 1253540 3 BST.E BST.E)) (BST.N 1253792 3 (BST.N 1253764 3 (BST.N 1253666 3 BST.E BST.E) BST.E) (BST.N 1255434 3 BST.E BST.E)))) (BST.N 1320472 2 (BST.N 1312034 2 (BST.N 1312024 2 (BST.N 1312018 2 (BST.N 1255808 2 BST.E BST.E) BST.E) (BST.N 1312026 5 BST.E BST.E)) (BST.N 1312050 5 (BST.N 1312048 2 (BST.N 1312040 2 BST.E BST.E) BST.E) (BST.N 1320466 2 BST.E BST.E))) (BST.N 1331848 1 (BST.N 1329704 1 (BST.N 1329314 2 (BST.N 1320474 5 BST.E BST.E) BST.E) (BST.N 1329760 1 BST.E BST.E)) (BST.N 1335944 1 (BST.N 1335940 1 (BST.N 1333768 1 BST.E BST.E) BST.E) (BST.N 1335948 4 BST.E BST.E)))))
private def t11_82 : BST := (BST.N 1360066 2 (BST.N 1352324 1 (BST.N 1344276 3 (BST.N 1343784 1 (BST.N 1337504 1 (BST.N 1337385 4 BST.E BST.E) BST.E) (BST.N 1343792 1 (BST.N 1343785 4 BST.E BST.E) BST.E)) (BST.N 1346144 1 (BST.N 1345864 2 (BST.N 1344304 3 BST.E BST.E) BST.E) (BST.N 1346368 1 BST.E BST.E))) (BST.N 1360034 2 (BST.N 1360020 2 (BST.N 1352340 4 (BST.N 1352336 1 BST.E BST.E) BST.E) (BST.N 1360024 2 BST.E BST.E)) (BST.N 1360048 2 (BST.N 1360038 5 (BST.N 1360036 2 BST.E BST.E) BST.E) (BST.N 1360052 5 BST.E BST.E)))) (BST.N 1360454 4 (BST.N 1360076 5 (BST.N 1360072 2 (BST.N 1360070 5 (BST.N 1360068 2 BST.E BST.E) BST.E) (BST.N 1360074 5 BST.E BST.E)) (BST.N 1360420 1 (BST.N 1360088 5 (BST.N 1360080 2 BST.E BST.E) BST.E) (BST.N 1360452 1 BST.E BST.E))) (BST.N 1360576 1 (BST.N 1360516 1 (BST.N 1360484 4 (BST.N 1360480 1 BST.E BST.E) BST.E) (BST.N 1360518 4 BST.E BST.E)) (BST.N 1360582 7 (BST.N 1360580 4 (BST.N 1360578 4 BST.E BST.E) BST.E) (BST.N 1361954 2 BST.E BST.E)))))
private def t11_83 : BST := BST.N 1337384 1 t11_81 t11_82
private def t11_84 : BST := BST.N 1247506 2 t11_80 t11_83
private def t11_85 : BST := (BST.N 1454116 2 (BST.N 1446668 3 (BST.N 1362024 5 (BST.N 1361992 2 (BST.N 1361961 5 (BST.N 1361960 2 BST.E BST.E) BST.E) (BST.N 1362017 5 (BST.N 1362016 2 BST.E BST.E) BST.E)) (BST.N 1362496 1 (BST.N 1362464 1 (BST.N 1362434 2 BST.E BST.E) BST.E) (BST.N 1362528 4 BST.E BST.E))) (BST.N 1448712 3 (BST.N 1448202 3 (BST.N 1448201 3 (BST.N 1446696 3 BST.E BST.E) BST.E) (BST.N 1448203 6 BST.E BST.E)) (BST.N 1454114 2 (BST.N 1451058 4 (BST.N 1451056 1 BST.E BST.E) BST.E) (BST.N 1454115 5 BST.E BST.E)))) (BST.N 1474864 1 (BST.N 1454124 5 (BST.N 1454120 2 (BST.N 1454118 5 (BST.N 1454117 5 BST.E BST.E) BST.E) (BST.N 1454121 5 BST.E BST.E)) (BST.N 1474856 1 (BST.N 1455138 3 (BST.N 1454125 8 BST.E BST.E) BST.E) (BST.N 1474857 4 BST.E BST.E))) (BST.N 1475280 3 (BST.N 1475220 3 (BST.N 1475172 3 (BST.N 1475108 1 BST.E BST.E) BST.E) (BST.N 1475268 3 BST.E BST.E)) (BST.N 1475396 3 (BST.N 1475376 3 (BST.N 1475348 3 BST.E BST.E) BST.E) (BST.N 1475424 3 BST.E BST.E)))))
private def t11_86 : BST := (BST.N 1577736 1 (BST.N 1577353 4 (BST.N 1577286 4 (BST.N 1476936 3 (BST.N 1476929 3 (BST.N 1476873 3 BST.E BST.E) BST.E) (BST.N 1577284 1 (BST.N 1477440 3 BST.E BST.E) BST.E)) (BST.N 1577292 4 (BST.N 1577290 4 (BST.N 1577288 1 BST.E BST.E) BST.E) (BST.N 1577352 1 BST.E BST.E))) (BST.N 1577610 4 (BST.N 1577608 1 (BST.N 1577355 7 (BST.N 1577354 4 BST.E BST.E) BST.E) (BST.N 1577609 4 BST.E BST.E)) (BST.N 1577733 4 (BST.N 1577732 1 (BST.N 1577611 7 BST.E BST.E) BST.E) (BST.N 1577734 4 BST.E BST.E)))) (BST.N 1578500 1 (BST.N 1577741 7 (BST.N 1577739 7 (BST.N 1577738 4 (BST.N 1577737 4 BST.E BST.E) BST.E) (BST.N 1577740 4 BST.E BST.E)) (BST.N 1578176 1 (BST.N 1578120 1 (BST.N 1578056 1 BST.E BST.E) BST.E) (BST.N 1578184 4 BST.E BST.E))) (BST.N 1579393 3 (BST.N 1578624 1 (BST.N 1578508 4 (BST.N 1578504 1 BST.E BST.E) BST.E) (BST.N 1578632 4 BST.E BST.E)) (BST.N 1583378 2 (BST.N 1582384 2 (BST.N 1579777 3 BST.E BST.E) BST.E) (BST.N 1584176 2 BST.E BST.E)))))
private def t11_87 : BST := BST.N 1476680 1 t11_85 t11_86
private def t11_88 : BST := (BST.N 1622154 3 (BST.N 1599506 2 (BST.N 1593544 2 (BST.N 1591504 2 (BST.N 1590412 3 (BST.N 1585921 3 BST.E BST.E) BST.E) (BST.N 1592480 1 (BST.N 1592368 1 BST.E BST.E) BST.E)) (BST.N 1598504 1 (BST.N 1598500 1 (BST.N 1595584 2 BST.E BST.E) BST.E) (BST.N 1598508 4 BST.E BST.E))) (BST.N 1609930 5 (BST.N 1609922 2 (BST.N 1600544 1 (BST.N 1599507 5 BST.E BST.E) BST.E) (BST.N 1609928 2 BST.E BST.E)) (BST.N 1614128 1 (BST.N 1610121 4 (BST.N 1610120 1 BST.E BST.E) BST.E) (BST.N 1614612 3 BST.E BST.E)))) (BST.N 1626188 3 (BST.N 1622180 3 (BST.N 1622168 3 (BST.N 1622164 3 (BST.N 1622156 3 BST.E BST.E) BST.E) (BST.N 1622178 3 BST.E BST.E)) (BST.N 1622196 6 (BST.N 1622192 3 (BST.N 1622182 6 BST.E BST.E) BST.E) (BST.N 1626186 3 BST.E BST.E))) (BST.N 1626314 6 (BST.N 1626306 3 (BST.N 1626250 4 (BST.N 1626248 1 BST.E BST.E) BST.E) (BST.N 1626312 3 BST.E BST.E)) (BST.N 1639720 3 (BST.N 1639692 3 (BST.N 1639528 3 BST.E BST.E) BST.E) (BST.N 1640722 3 BST.E BST.E)))))
private def t11_89 : BST := (BST.N 1671496 1 (BST.N 1656851 5 (BST.N 1654866 3 (BST.N 1641234 4 (BST.N 1641232 1 (BST.N 1641009 4 BST.E BST.E) BST.E) (BST.N 1654865 3 BST.E BST.E)) (BST.N 1655972 3 (BST.N 1655948 3 (BST.N 1654867 6 BST.E BST.E) BST.E) (BST.N 1656850 2 BST.E BST.E))) (BST.N 1656994 3 (BST.N 1656882 4 (BST.N 1656881 4 (BST.N 1656880 1 BST.E BST.E) BST.E) (BST.N 1656883 7 BST.E BST.E)) (BST.N 1671464 1 (BST.N 1658016 3 (BST.N 1657008 3 BST.E BST.E) BST.E) (BST.N 1671492 1 BST.E BST.E)))) (BST.N 1671762 3 (BST.N 1671568 1 (BST.N 1671560 1 (BST.N 1671556 1 (BST.N 1671500 4 BST.E BST.E) BST.E) (BST.N 1671564 4 BST.E BST.E)) (BST.N 1671584 1 (BST.N 1671576 4 (BST.N 1671572 4 BST.E BST.E) BST.E) (BST.N 1671761 3 BST.E BST.E))) (BST.N 1671874 3 (BST.N 1671825 3 (BST.N 1671777 3 (BST.N 1671763 6 BST.E BST.E) BST.E) (BST.N 1671873 3 BST.E BST.E)) (BST.N 1671889 6 (BST.N 1671888 3 (BST.N 1671875 6 BST.E BST.E) BST.E) (BST.N 1671984 3 BST.E BST.E)))))
private def t11_90 : BST := BST.N 1641008 1 t11_88 t11_89
private def t11_91 : BST := BST.N 1584400 2 t11_87 t11_90
private def t11_92 : BST := BST.N 1361955 5 t11_84 t11_91
private def t11_93 : BST := BST.N 1116440 2 t11_77 t11_92
private def t11_94 : BST := (BST.N 1708812 4 (BST.N 1708354 2 (BST.N 1706816 1 (BST.N 1706576 1 (BST.N 1706384 1 (BST.N 1705124 2 BST.E BST.E) BST.E) (BST.N 1706768 1 (BST.N 1706577 4 BST.E BST.E) BST.E)) (BST.N 1707280 1 (BST.N 1707200 1 (BST.N 1707088 1 BST.E BST.E) BST.E) (BST.N 1707392 1 BST.E BST.E))) (BST.N 1708364 5 (BST.N 1708360 2 (BST.N 1708358 5 (BST.N 1708356 2 BST.E BST.E) BST.E) (BST.N 1708362 5 BST.E BST.E)) (BST.N 1708808 1 (BST.N 1708805 4 (BST.N 1708804 1 BST.E BST.E) BST.E) (BST.N 1708809 4 BST.E BST.E)))) (BST.N 1713456 3 (BST.N 1712419 5 (BST.N 1710849 3 (BST.N 1710400 1 (BST.N 1708813 7 BST.E BST.E) BST.E) (BST.N 1712418 2 BST.E BST.E)) (BST.N 1713428 3 (BST.N 1713412 1 (BST.N 1713188 1 BST.E BST.E) BST.E) (BST.N 1713440 1 BST.E BST.E))) (BST.N 1770081 3 (BST.N 1715472 3 (BST.N 1715456 1 (BST.N 1714450 3 BST.E BST.E) BST.E) (BST.N 1770065 3 BST.E BST.E)) (BST.N 1770136 3 (BST.N 1770129 3 (BST.N 1770121 3 BST.E BST.E) BST.E) (BST.N 1770137 6 BST.E BST.E)))))
private def t11_95 : BST := (BST.N 2107589 5 (BST.N 1771200 3 (BST.N 1770336 3 (BST.N 1770264 3 (BST.N 1770193 6 (BST.N 1770192 3 BST.E BST.E) BST.E) (BST.N 1770288 3 (BST.N 1770280 3 BST.E BST.E) BST.E)) (BST.N 1770912 3 (BST.N 1770884 3 (BST.N 1770660 3 BST.E BST.E) BST.E) (BST.N 1771104 3 BST.E BST.E))) (BST.N 1772049 3 (BST.N 1771906 3 (BST.N 1771794 3 (BST.N 1771665 3 BST.E BST.E) BST.E) (BST.N 1771920 3 BST.E BST.E)) (BST.N 2107540 2 (BST.N 1772928 3 (BST.N 1772304 3 BST.E BST.E) BST.E) (BST.N 2107588 2 BST.E BST.E)))) (BST.N 2114834 2 (BST.N 2107717 5 (BST.N 2107668 2 (BST.N 2107601 5 (BST.N 2107600 2 BST.E BST.E) BST.E) (BST.N 2107716 2 BST.E BST.E)) (BST.N 2107792 2 (BST.N 2107781 5 (BST.N 2107780 2 BST.E BST.E) BST.E) (BST.N 2107796 5 BST.E BST.E))) (BST.N 2114864 2 (BST.N 2114850 2 (BST.N 2114842 5 (BST.N 2114840 2 BST.E BST.E) BST.E) (BST.N 2114856 2 BST.E BST.E)) (BST.N 2115112 2 (BST.N 2115108 2 (BST.N 2114866 5 BST.E BST.E) BST.E) (BST.N 2115116 5 BST.E BST.E)))))
private def t11_96 : BST := BST.N 1770177 3 t11_94 t11_95
private def t11_97 : BST := (BST.N 2118402 2 (BST.N 2116197 7 (BST.N 2116164 1 (BST.N 2116137 4 (BST.N 2116136 2 (BST.N 2116133 4 BST.E BST.E) BST.E) (BST.N 2116141 7 (BST.N 2116140 5 BST.E BST.E) BST.E)) (BST.N 2116193 4 (BST.N 2116192 1 (BST.N 2116165 4 BST.E BST.E) BST.E) (BST.N 2116196 4 BST.E BST.E))) (BST.N 2116652 5 (BST.N 2116644 2 (BST.N 2116632 2 (BST.N 2116628 2 BST.E BST.E) BST.E) (BST.N 2116648 2 BST.E BST.E)) (BST.N 2117922 2 (BST.N 2116660 5 (BST.N 2116656 2 BST.E BST.E) BST.E) (BST.N 2117923 5 BST.E BST.E)))) (BST.N 2133252 1 (BST.N 2120224 2 (BST.N 2118433 5 (BST.N 2118432 2 (BST.N 2118403 5 BST.E BST.E) BST.E) (BST.N 2119728 2 BST.E BST.E)) (BST.N 2123270 4 (BST.N 2123269 4 (BST.N 2123268 1 BST.E BST.E) BST.E) (BST.N 2124804 1 BST.E BST.E))) (BST.N 2133261 7 (BST.N 2133257 4 (BST.N 2133256 1 (BST.N 2133253 4 BST.E BST.E) BST.E) (BST.N 2133260 4 BST.E BST.E)) (BST.N 2133272 4 (BST.N 2133268 4 (BST.N 2133264 1 BST.E BST.E) BST.E) (BST.N 2135234 3 BST.E BST.E)))))
private def t11_98 : BST := (BST.N 2175121 3 (BST.N 2167844 1 (BST.N 2149385 3 (BST.N 2143298 3 (BST.N 2139408 1 (BST.N 2139210 3 BST.E BST.E) BST.E) (BST.N 2149380 1 (BST.N 2147593 3 BST.E BST.E) BST.E)) (BST.N 2167344 1 (BST.N 2149389 6 (BST.N 2149388 3 BST.E BST.E) BST.E) (BST.N 2167345 4 BST.E BST.E))) (BST.N 2171473 4 (BST.N 2168000 1 (BST.N 2167968 1 (BST.N 2167904 1 BST.E BST.E) BST.E) (BST.N 2171472 1 BST.E BST.E)) (BST.N 2171666 3 (BST.N 2171475 7 (BST.N 2171474 4 BST.E BST.E) BST.E) (BST.N 2171714 3 BST.E BST.E)))) (BST.N 2200707 5 (BST.N 2199714 2 (BST.N 2187843 5 (BST.N 2187842 2 (BST.N 2175184 3 BST.E BST.E) BST.E) (BST.N 2188034 3 BST.E BST.E)) (BST.N 2199729 5 (BST.N 2199728 2 (BST.N 2199715 5 BST.E BST.E) BST.E) (BST.N 2200706 2 BST.E BST.E))) (BST.N 2232880 1 (BST.N 2232868 1 (BST.N 2203724 3 (BST.N 2203722 3 BST.E BST.E) BST.E) (BST.N 2232869 4 BST.E BST.E)) (BST.N 2245385 3 (BST.N 2232884 4 (BST.N 2232881 4 BST.E BST.E) BST.E) (BST.N 2245409 3 BST.E BST.E)))))
private def t11_99 : BST := BST.N 2138512 1 t11_97 t11_98
private def t11_100 : BST := BST.N 2116132 2 t11_96 t11_99
private def t11_101 : BST := (BST.N 2267397 4 (BST.N 2249504 2 (BST.N 2249026 2 (BST.N 2246180 2 (BST.N 2245906 2 (BST.N 2245417 6 BST.E BST.E) BST.E) (BST.N 2248995 5 (BST.N 2248994 2 BST.E BST.E) BST.E)) (BST.N 2249252 2 (BST.N 2249058 5 (BST.N 2249056 2 BST.E BST.E) BST.E) (BST.N 2249253 5 BST.E BST.E))) (BST.N 2264324 1 (BST.N 2262211 5 (BST.N 2262210 2 (BST.N 2249505 5 BST.E BST.E) BST.E) (BST.N 2264144 1 BST.E BST.E)) (BST.N 2264340 4 (BST.N 2264336 1 (BST.N 2264325 4 BST.E BST.E) BST.E) (BST.N 2267396 1 BST.E BST.E)))) (BST.N 2294353 4 (BST.N 2294312 1 (BST.N 2281510 4 (BST.N 2281509 4 (BST.N 2281508 1 BST.E BST.E) BST.E) (BST.N 2281540 1 BST.E BST.E)) (BST.N 2294321 4 (BST.N 2294320 1 (BST.N 2294313 4 BST.E BST.E) BST.E) (BST.N 2294352 1 BST.E BST.E))) (BST.N 2294416 1 (BST.N 2294408 1 (BST.N 2294369 4 (BST.N 2294368 1 BST.E BST.E) BST.E) (BST.N 2294409 4 BST.E BST.E)) (BST.N 2294425 7 (BST.N 2294424 4 (BST.N 2294417 4 BST.E BST.E) BST.E) (BST.N 2294464 1 BST.E BST.E)))))
private def t11_102 : BST := (BST.N 2310976 1 (BST.N 2310450 4 (BST.N 2298918 4 (BST.N 2298416 1 (BST.N 2294481 7 (BST.N 2294480 4 BST.E BST.E) BST.E) (BST.N 2298916 1 (BST.N 2298417 4 BST.E BST.E) BST.E)) (BST.N 2310440 1 (BST.N 2299424 1 (BST.N 2298976 1 BST.E BST.E) BST.E) (BST.N 2310448 1 BST.E BST.E))) (BST.N 2310752 1 (BST.N 2310696 2 (BST.N 2310474 4 (BST.N 2310472 1 BST.E BST.E) BST.E) (BST.N 2310697 5 BST.E BST.E)) (BST.N 2310944 1 (BST.N 2310920 1 (BST.N 2310753 4 BST.E BST.E) BST.E) (BST.N 2310952 4 BST.E BST.E)))) (BST.N 2363811 7 (BST.N 2361732 1 (BST.N 2361672 1 (BST.N 2361669 4 (BST.N 2361668 1 BST.E BST.E) BST.E) (BST.N 2361676 4 BST.E BST.E)) (BST.N 2363809 4 (BST.N 2363808 1 (BST.N 2361733 4 BST.E BST.E) BST.E) (BST.N 2363810 4 BST.E BST.E))) (BST.N 2365601 3 (BST.N 2364576 1 (BST.N 2364466 4 (BST.N 2364464 1 BST.E BST.E) BST.E) (BST.N 2364578 4 BST.E BST.E)) (BST.N 2368586 4 (BST.N 2368584 1 (BST.N 2365825 3 BST.E BST.E) BST.E) (BST.N 2369732 2 BST.E BST.E)))))
private def t11_103 : BST := BST.N 2294465 4 t11_101 t11_102
private def t11_104 : BST := (BST.N 2425162 4 (BST.N 2382340 1 (BST.N 2378280 2 (BST.N 2372118 5 (BST.N 2372116 2 (BST.N 2372114 2 BST.E BST.E) BST.E) (BST.N 2378276 2 (BST.N 2372240 2 BST.E BST.E) BST.E)) (BST.N 2378336 2 (BST.N 2378308 2 (BST.N 2378284 5 BST.E BST.E) BST.E) (BST.N 2378340 5 BST.E BST.E))) (BST.N 2385992 1 (BST.N 2385988 1 (BST.N 2384454 4 (BST.N 2384452 1 BST.E BST.E) BST.E) (BST.N 2385989 4 BST.E BST.E)) (BST.N 2425158 4 (BST.N 2425156 1 (BST.N 2385996 4 BST.E BST.E) BST.E) (BST.N 2425160 1 BST.E BST.E)))) (BST.N 2433220 2 (BST.N 2430114 3 (BST.N 2429584 1 (BST.N 2429488 1 (BST.N 2425164 4 BST.E BST.E) BST.E) (BST.N 2430112 1 BST.E BST.E)) (BST.N 2433098 3 (BST.N 2430594 3 (BST.N 2430496 1 BST.E BST.E) BST.E) (BST.N 2433100 3 BST.E BST.E))) (BST.N 2433618 4 (BST.N 2433228 5 (BST.N 2433224 2 (BST.N 2433221 5 BST.E BST.E) BST.E) (BST.N 2433616 1 BST.E BST.E)) (BST.N 2433728 1 (BST.N 2433688 3 (BST.N 2433672 1 BST.E BST.E) BST.E) (BST.N 2433744 3 BST.E BST.E)))))
private def t11_105 : BST := (BST.N 2492740 1 (BST.N 2491696 2 (BST.N 2491554 2 (BST.N 2437760 1 (BST.N 2437650 4 (BST.N 2437648 1 BST.E BST.E) BST.E) (BST.N 2437776 3 BST.E BST.E)) (BST.N 2491666 2 (BST.N 2491587 5 (BST.N 2491586 2 BST.E BST.E) BST.E) (BST.N 2491682 2 BST.E BST.E))) (BST.N 2491810 5 (BST.N 2491779 5 (BST.N 2491778 2 (BST.N 2491698 5 BST.E BST.E) BST.E) (BST.N 2491808 2 BST.E BST.E)) (BST.N 2492000 2 (BST.N 2491984 2 (BST.N 2491952 2 BST.E BST.E) BST.E) (BST.N 2492096 2 BST.E BST.E)))) (BST.N 2493632 1 (BST.N 2493188 1 (BST.N 2492804 1 (BST.N 2492748 4 (BST.N 2492744 1 BST.E BST.E) BST.E) (BST.N 2492996 1 BST.E BST.E)) (BST.N 2493248 1 (BST.N 2493196 4 (BST.N 2493192 1 BST.E BST.E) BST.E) (BST.N 2493252 4 BST.E BST.E))) (BST.N 2495236 1 (BST.N 2495024 1 (BST.N 2495012 1 (BST.N 2493824 1 BST.E BST.E) BST.E) (BST.N 2495028 4 BST.E BST.E)) (BST.N 2495538 4 (BST.N 2495536 1 (BST.N 2495264 1 BST.E BST.E) BST.E) (BST.N 2496016 1 BST.E BST.E)))))
private def t11_106 : BST := BST.N 2437265 3 t11_104 t11_105
private def t11_107 : BST := BST.N 2370632 2 t11_103 t11_106
private def t11_108 : BST := BST.N 2245416 3 t11_100 t11_107
private def t11_109 : BST := (BST.N 2624068 1 (BST.N 2507528 2 (BST.N 2507074 2 (BST.N 2507026 2 (BST.N 2497028 1 (BST.N 2496048 4 BST.E BST.E) BST.E) (BST.N 2507034 5 (BST.N 2507032 2 BST.E BST.E) BST.E)) (BST.N 2507082 5 (BST.N 2507080 2 (BST.N 2507075 5 BST.E BST.E) BST.E) (BST.N 2507332 2 BST.E BST.E))) (BST.N 2624036 1 (BST.N 2511364 1 (BST.N 2510868 2 (BST.N 2507584 2 BST.E BST.E) BST.E) (BST.N 2511616 1 BST.E BST.E)) (BST.N 2624049 4 (BST.N 2624048 1 (BST.N 2624037 4 BST.E BST.E) BST.E) (BST.N 2624052 4 BST.E BST.E)))) (BST.N 2634050 2 (BST.N 2624097 4 (BST.N 2624081 4 (BST.N 2624080 1 (BST.N 2624069 4 BST.E BST.E) BST.E) (BST.N 2624096 1 BST.E BST.E)) (BST.N 2626193 3 (BST.N 2624101 7 (BST.N 2624100 4 BST.E BST.E) BST.E) (BST.N 2632004 2 BST.E BST.E))) (BST.N 2639144 3 (BST.N 2639113 3 (BST.N 2634499 5 (BST.N 2634498 2 BST.E BST.E) BST.E) (BST.N 2639128 3 BST.E BST.E)) (BST.N 2640932 2 (BST.N 2640916 2 (BST.N 2639152 3 BST.E BST.E) BST.E) (BST.N 2640944 2 BST.E BST.E)))))
private def t11_110 : BST := (BST.N 2691729 4 (BST.N 2671881 3 (BST.N 2659408 1 (BST.N 2655372 3 (BST.N 2655369 3 (BST.N 2649092 1 BST.E BST.E) BST.E) (BST.N 2658628 1 (BST.N 2655373 6 BST.E BST.E) BST.E)) (BST.N 2667537 3 (BST.N 2663496 1 (BST.N 2659520 1 BST.E BST.E) BST.E) (BST.N 2667584 1 BST.E BST.E))) (BST.N 2687571 6 (BST.N 2687569 3 (BST.N 2674770 3 (BST.N 2671896 3 BST.E BST.E) BST.E) (BST.N 2687570 3 BST.E BST.E)) (BST.N 2688608 2 (BST.N 2688552 2 (BST.N 2687585 3 BST.E BST.E) BST.E) (BST.N 2691728 1 BST.E BST.E)))) (BST.N 2720132 1 (BST.N 2720068 1 (BST.N 2720040 1 (BST.N 2704680 3 (BST.N 2692737 3 BST.E BST.E) BST.E) (BST.N 2720048 1 BST.E BST.E)) (BST.N 2720096 1 (BST.N 2720076 4 (BST.N 2720072 1 BST.E BST.E) BST.E) (BST.N 2720104 4 BST.E BST.E))) (BST.N 2720152 4 (BST.N 2720144 1 (BST.N 2720140 4 (BST.N 2720136 1 BST.E BST.E) BST.E) (BST.N 2720148 4 BST.E BST.E)) (BST.N 2720905 3 (BST.N 2720176 4 (BST.N 2720160 1 BST.E BST.E) BST.E) (BST.N 2720908 3 BST.E BST.E)))))
private def t11_111 : BST := BST.N 2640948 5 t11_109 t11_110
private def t11_112 : BST := (BST.N 2886020 1 (BST.N 2723984 1 (BST.N 2721164 6 (BST.N 2721036 3 (BST.N 2720968 3 (BST.N 2720961 3 BST.E BST.E) BST.E) (BST.N 2721160 3 (BST.N 2721156 3 BST.E BST.E) BST.E)) (BST.N 2723920 1 (BST.N 2723910 4 (BST.N 2723908 1 BST.E BST.E) BST.E) (BST.N 2723922 4 BST.E BST.E))) (BST.N 2724868 1 (BST.N 2724034 4 (BST.N 2724032 1 (BST.N 2723985 4 BST.E BST.E) BST.E) (BST.N 2724048 4 BST.E BST.E)) (BST.N 2725056 3 (BST.N 2724993 3 (BST.N 2724869 4 BST.E BST.E) BST.E) (BST.N 2885956 1 BST.E BST.E)))) (BST.N 2886848 1 (BST.N 2886404 1 (BST.N 2886240 1 (BST.N 2886212 1 (BST.N 2886180 1 BST.E BST.E) BST.E) (BST.N 2886244 4 BST.E BST.E)) (BST.N 2886752 1 (BST.N 2886468 4 (BST.N 2886464 1 BST.E BST.E) BST.E) (BST.N 2886816 1 BST.E BST.E))) (BST.N 2890112 1 (BST.N 2889232 1 (BST.N 2888336 1 (BST.N 2887040 1 BST.E BST.E) BST.E) (BST.N 2889344 1 BST.E BST.E)) (BST.N 2892358 4 (BST.N 2892356 1 (BST.N 2890496 1 BST.E BST.E) BST.E) (BST.N 2892872 1 BST.E BST.E)))))
private def t11_113 : BST := (BST.N 2908241 4 (BST.N 2902113 3 (BST.N 2896402 2 (BST.N 2893392 2 (BST.N 2893376 1 (BST.N 2893336 2 BST.E BST.E) BST.E) (BST.N 2894912 1 (BST.N 2893892 1 BST.E BST.E) BST.E)) (BST.N 2897408 1 (BST.N 2896406 5 (BST.N 2896404 2 BST.E BST.E) BST.E) (BST.N 2897424 2 BST.E BST.E))) (BST.N 2908230 4 (BST.N 2908228 1 (BST.N 2902117 6 (BST.N 2902116 3 BST.E BST.E) BST.E) (BST.N 2908229 4 BST.E BST.E)) (BST.N 2908236 4 (BST.N 2908234 4 (BST.N 2908232 1 BST.E BST.E) BST.E) (BST.N 2908240 1 BST.E BST.E)))) (BST.N 2950536 2 (BST.N 2910276 2 (BST.N 2908248 4 (BST.N 2908243 7 (BST.N 2908242 4 BST.E BST.E) BST.E) (BST.N 2908250 7 BST.E BST.E)) (BST.N 2950344 2 (BST.N 2949714 3 (BST.N 2910277 5 BST.E BST.E) BST.E) (BST.N 2950440 2 BST.E BST.E))) (BST.N 2950848 2 (BST.N 2950752 2 (BST.N 2950696 2 (BST.N 2950560 2 BST.E BST.E) BST.E) (BST.N 2950792 2 BST.E BST.E)) (BST.N 2953858 2 (BST.N 2953746 2 (BST.N 2953361 3 BST.E BST.E) BST.E) (BST.N 2953872 2 BST.E BST.E)))))
private def t11_114 : BST := BST.N 2893320 1 t11_112 t11_113
private def t11_115 : BST := BST.N 2720909 6 t11_111 t11_114
private def t11_116 : BST := (BST.N 3156113 3 (BST.N 3155218 3 (BST.N 3154584 3 (BST.N 3154573 6 (BST.N 3154572 3 (BST.N 3154569 3 BST.E BST.E) BST.E) (BST.N 3154580 3 (BST.N 3154577 3 BST.E BST.E) BST.E)) (BST.N 3154708 3 (BST.N 3154706 3 (BST.N 3154585 6 BST.E BST.E) BST.E) (BST.N 3154710 6 BST.E BST.E))) (BST.N 3155474 3 (BST.N 3155466 3 (BST.N 3155222 6 (BST.N 3155220 3 BST.E BST.E) BST.E) (BST.N 3155468 3 BST.E BST.E)) (BST.N 3155480 3 (BST.N 3155478 6 (BST.N 3155476 3 BST.E BST.E) BST.E) (BST.N 3155482 6 BST.E BST.E)))) (BST.N 3166756 1 (BST.N 3158786 2 (BST.N 3157016 3 (BST.N 3156368 3 (BST.N 3156353 3 BST.E BST.E) BST.E) (BST.N 3157264 3 BST.E BST.E)) (BST.N 3164768 1 (BST.N 3159554 2 (BST.N 3158787 5 BST.E BST.E) BST.E) (BST.N 3164769 4 BST.E BST.E))) (BST.N 3171842 2 (BST.N 3168800 1 (BST.N 3168352 1 (BST.N 3166757 4 BST.E BST.E) BST.E) (BST.N 3168801 4 BST.E BST.E)) (BST.N 3183009 4 (BST.N 3183008 1 (BST.N 3180824 2 BST.E BST.E) BST.E) (BST.N 3187088 1 BST.E BST.E)))))
private def t11_117 : BST := (BST.N 3244392 5 (BST.N 3228257 3 (BST.N 3199014 4 (BST.N 3197016 3 (BST.N 3197009 3 (BST.N 3191169 4 BST.E BST.E) BST.E) (BST.N 3199013 4 (BST.N 3199012 1 BST.E BST.E) BST.E)) (BST.N 3219860 4 (BST.N 3219856 1 (BST.N 3219844 1 BST.E BST.E) BST.E) (BST.N 3220242 3 BST.E BST.E))) (BST.N 3244336 2 (BST.N 3244312 2 (BST.N 3244308 2 (BST.N 3229224 2 BST.E BST.E) BST.E) (BST.N 3244328 2 BST.E BST.E)) (BST.N 3244364 5 (BST.N 3244360 2 (BST.N 3244356 2 BST.E BST.E) BST.E) (BST.N 3244384 2 BST.E BST.E)))) (BST.N 3279384 2 (BST.N 3252612 2 (BST.N 3252377 5 (BST.N 3252376 2 (BST.N 3252372 2 BST.E BST.E) BST.E) (BST.N 3252500 3 BST.E BST.E)) (BST.N 3279056 2 (BST.N 3252628 5 (BST.N 3252624 2 BST.E BST.E) BST.E) (BST.N 3279057 5 BST.E BST.E))) (BST.N 3281445 5 (BST.N 3279441 5 (BST.N 3279440 2 (BST.N 3279385 5 BST.E BST.E) BST.E) (BST.N 3281444 2 BST.E BST.E)) (BST.N 3309730 2 (BST.N 3282468 3 (BST.N 3282018 3 BST.E BST.E) BST.E) (BST.N 3309731 5 BST.E BST.E)))))
private def t11_118 : BST := BST.N 3191168 1 t11_116 t11_117
private def t11_119 : BST := (BST.N 3343152 3 (BST.N 3313988 2 (BST.N 3313701 4 (BST.N 3311896 2 (BST.N 3309734 5 (BST.N 3309733 5 BST.E BST.E) BST.E) (BST.N 3313700 1 (BST.N 3311944 2 BST.E BST.E) BST.E)) (BST.N 3313764 3 (BST.N 3313762 3 (BST.N 3313702 4 BST.E BST.E) BST.E) (BST.N 3313766 6 BST.E BST.E))) (BST.N 3342993 3 (BST.N 3342929 3 (BST.N 3316032 2 (BST.N 3314016 2 BST.E BST.E) BST.E) (BST.N 3342985 3 BST.E BST.E)) (BST.N 3343128 3 (BST.N 3343001 6 (BST.N 3343000 3 BST.E BST.E) BST.E) (BST.N 3343144 3 BST.E BST.E)))) (BST.N 3343778 5 (BST.N 3343650 2 (BST.N 3343526 5 (BST.N 3343524 2 (BST.N 3343522 2 BST.E BST.E) BST.E) (BST.N 3343554 2 BST.E BST.E)) (BST.N 3343750 5 (BST.N 3343748 2 (BST.N 3343746 2 BST.E BST.E) BST.E) (BST.N 3343776 2 BST.E BST.E))) (BST.N 3414177 3 (BST.N 3410248 1 (BST.N 3344064 2 (BST.N 3343968 2 BST.E BST.E) BST.E) (BST.N 3413154 3 BST.E BST.E)) (BST.N 3416712 1 (BST.N 3416708 1 (BST.N 3414401 3 BST.E BST.E) BST.E) (BST.N 3416716 4 BST.E BST.E)))))
private def t11_120 : BST := (BST.N 3540354 2 (BST.N 3426856 2 (BST.N 3417624 3 (BST.N 3417610 3 (BST.N 3416728 4 (BST.N 3416724 4 BST.E BST.E) BST.E) (BST.N 3417618 3 BST.E BST.E)) (BST.N 3424836 1 (BST.N 3421698 2 (BST.N 3417626 6 BST.E BST.E) BST.E) (BST.N 3424838 4 BST.E BST.E))) (BST.N 3540162 2 (BST.N 3430944 2 (BST.N 3428900 2 (BST.N 3426912 2 BST.E BST.E) BST.E) (BST.N 3540130 2 BST.E BST.E)) (BST.N 3540272 2 (BST.N 3540258 2 (BST.N 3540242 2 BST.E BST.E) BST.E) (BST.N 3540274 5 BST.E BST.E)))) (BST.N 3542208 2 (BST.N 3540576 2 (BST.N 3540528 2 (BST.N 3540386 5 (BST.N 3540384 2 BST.E BST.E) BST.E) (BST.N 3540560 2 BST.E BST.E)) (BST.N 3541768 2 (BST.N 3541320 2 (BST.N 3540672 2 BST.E BST.E) BST.E) (BST.N 3541824 2 BST.E BST.E))) (BST.N 3543812 2 (BST.N 3543331 5 (BST.N 3543330 2 (BST.N 3542400 2 BST.E BST.E) BST.E) (BST.N 3543588 2 BST.E BST.E)) (BST.N 3544608 2 (BST.N 3544098 2 (BST.N 3543840 2 BST.E BST.E) BST.E) (BST.N 3545856 2 BST.E BST.E)))))
private def t11_121 : BST := BST.N 3416720 1 t11_119 t11_120
private def t11_122 : BST := BST.N 3309732 2 t11_118 t11_121
private def t11_123 : BST := BST.N 2954880 2 t11_115 t11_122
private def t11_124 : BST := BST.N 2496032 1 t11_108 t11_123
private def t11_125 : BST := BST.N 1672032 3 t11_93 t11_124
private def t11_126 : BST := BST.N 623757 6 t11_62 t11_125

def tree11 : BST := t11_126

theorem upper_D11 : ∀ w : List Bool, Admissible 3 11 w → 3 * w.count true ≤ 1 * w.length + 10 :=
  affine_bound_of_bst (D := 11) (p := 1) (q := 3) (M := 10)
    (by decide) (by decide) (by decide) ok1_11 tree11
    ok1_11_of_gen (by decide) (by decide)

/-! #### Cyclic witnesses for `1 ≤ D ≤ 11` -/

def pat3  : List Bool := [false, true, true]
def pat4  : List Bool := [false, false, true, true]
def pat9  : List Bool := [false, false, false, true, false, true, true, false, true]
def pat10 : List Bool := [false, false, false, false, false, true, true, false, true, true]
def pat11 : List Bool := [false, false, false, true, false, true, false, false, true, false, true]
def pat12 : List Bool := [false, false, false, false, true, false, false, true, true, false, false, true]

theorem pat3_cyclic  : checkCyclicFree pat3  = true := by decide
theorem pat4_cyclic  : checkCyclicFree pat4  = true := by decide
theorem pat9_cyclic  : checkCyclicFree pat9  = true := by decide
theorem pat10_cyclic : checkCyclicFree pat10 = true := by decide
theorem pat11_cyclic : checkCyclicFree pat11 = true := by decide
theorem pat12_cyclic : checkCyclicFree pat12 = true := by decide

theorem density_D1_to_D2 (D : Nat) (h1 : 1 ≤ D) (h2 : D ≤ 2) : IsDensity 3 D 2 3 :=
  isDensity_of_periodic_and_upper (pat := pat3) (by decide) (by decide) (by decide)
    (periodic_of_cyclic pat3_cyclic (by show D < 3; omega))
    (fun w hw => upper_D1 w (admissible_smaller_cutoff hw h1))

theorem density_D3 : IsDensity 3 3 1 2 :=
  isDensity_of_periodic_and_upper (pat := pat4) (by decide) (by decide) (by decide)
    (periodic_of_cyclic pat4_cyclic (by decide)) upper_D3

theorem density_D4_to_D8 (D : Nat) (h4 : 4 ≤ D) (h8 : D ≤ 8) : IsDensity 3 D 4 9 :=
  isDensity_of_periodic_and_upper (pat := pat9) (by decide) (by decide) (by decide)
    (periodic_of_cyclic pat9_cyclic (by show D < 9; omega))
    (fun w hw => upper_D4 w (admissible_smaller_cutoff hw h4))

theorem density_D9 : IsDensity 3 9 2 5 :=
  isDensity_of_periodic_and_upper (pat := pat10) (by decide) (by decide) (by decide)
    (periodic_of_cyclic pat10_cyclic (by decide)) upper_D9

theorem density_D10 : IsDensity 3 10 4 11 :=
  isDensity_of_periodic_and_upper (pat := pat11) (by decide) (by decide) (by decide)
    (periodic_of_cyclic pat11_cyclic (by decide)) upper_D10

theorem density_D11 : IsDensity 3 11 1 3 :=
  isDensity_of_periodic_and_upper (pat := pat12) (by decide) (by decide) (by decide)
    (periodic_of_cyclic pat12_cyclic (by decide)) upper_D11

end StrictPrefixCertEngine
