import Cutoff27Period35

/-! Four-term progressions at period 54 and cutoff 27. Each of the three
residue classes modulo 3 contains a cyclic subproblem on 18 sites. -/

namespace Cutoff27Period54
open Cutoff27Period35

/-- Bit i is set precisely when the progression starting at i is occupied. -/
private abbrev noFour (w : BitVec 18) (d : Nat) : Prop :=
  w &&& w.rotateRight d &&& w.rotateRight (2*d) &&& w.rotateRight (3*d) = 0

private def maskOf (f : Nat → Bool) : BitVec 18 :=
  BitVec.ofBoolListLE ((List.range 18).map f)

private theorem get_mask (f : Nat → Bool) {i : Nat} (hi : i < 18) :
    (maskOf f).getLsbD i = f i := by
  change (BitVec.ofBoolListLE ((List.range 18).map f)).getLsbD i = f i
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- All pairs of opposite sites are disjoint at step nine. -/
private def Disjoint (xs ys : List Bool) : Prop :=
  ∀ i, xs.getD i false = true → ys.getD i false = false

private theorem disjoint_tail {x y : Bool} {xs ys : List Bool}
    (h : Disjoint (x::xs) (y::ys)) : Disjoint xs ys :=
  fun i => h (i+1)

private theorem disjoint_count {xs ys : List Bool} (len : xs.length = ys.length)
    (dis : Disjoint xs ys) : xs.count true + ys.count true ≤ xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have tail := ih (by simpa using len : xs.length = ys.length) (disjoint_tail dis)
      have head := dis 0
      cases x <;> cases y <;> simp_all <;> omega

private def passes (xs : List Bool) : Bool :=
  let w := (BitVec.ofBoolListLE xs).setWidth 18
  !(decide (noFour w 6) && decide (noFour w 1) && decide (noFour w 2) &&
    decide (noFour w 3) && decide (noFour w 4) && decide (noFour w 5) &&
    decide (noFour w 7) && decide (noFour w 8))

/-- An eight-site counterexample occupies eight or nine of the nine opposite pairs.
For each occupied pair try each orientation, and allow at most one empty pair. -/
private def checkPairs (test : List Bool → Bool) : Nat → Nat → List Bool → List Bool → Bool
  | 0, _, left, right => test (left.reverse ++ right.reverse)
  | n+1, budget, left, right =>
    checkPairs test n budget (true::left) (false::right) &&
    checkPairs test n budget (false::left) (true::right) &&
    (budget == 0 || checkPairs test n (budget-1) (false::left) (false::right))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem all_pairs_checked : checkPairs passes 9 1 [] [] = true := by decide +kernel

private theorem check_sound (test : List Bool → Bool) (xs ys left right : List Bool) (budget : Nat)
    (len : xs.length = ys.length) (dis : Disjoint xs ys)
    (enough : xs.length ≤ xs.count true + ys.count true + budget)
    (check : checkPairs test xs.length budget left right = true) :
    test ((left.reverse ++ xs) ++ (right.reverse ++ ys)) = true := by
  induction xs generalizing ys left right budget with
  | nil => cases ys <;> simp_all [checkPairs]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have lens : xs.length = ys.length := by simpa using len
      have tail := disjoint_tail dis
      have maxTail := disjoint_count lens tail
      have head := dis 0
      simp only [List.length_cons, checkPairs, Bool.and_eq_true, Bool.or_eq_true] at check
      cases x <;> cases y
      · have bpos : 0 < budget := by simp at enough; omega
        have hc := check.2.resolve_left (by simp; omega)
        have hb : xs.length ≤ xs.count true + ys.count true + (budget-1) := by simp at enough; omega
        simpa using ih _ (false::left) (false::right) _ lens tail hb hc
      · have hb : xs.length ≤ xs.count true + ys.count true + budget := by simp at enough; omega
        simpa using ih _ (false::left) (true::right) _ lens tail hb check.1.2
      · have hb : xs.length ≤ xs.count true + ys.count true + budget := by simp at enough; omega
        simpa using ih _ (true::left) (false::right) _ lens tail hb check.1.1
      · simp at head

private theorem passes_impossible (f : Nat → Bool)
    (legal : ∀ d, 1 ≤ d → d ≤ 9 → noFour (maskOf f) d) :
    passes ((List.range 18).map f) = false := by
  have castEq : ((BitVec.ofBoolListLE ((List.range 18).map f)).setWidth 18) = maskOf f := by
    change (maskOf f).setWidth 18 = maskOf f
    simp
  have all (d : Nat) (h : 1 ≤ d) (h' : d ≤ 9) :
      decide (noFour (maskOf f) d) = true := decide_eq_true (legal d h h')
  simp only [passes, castEq]
  rw [all 1 (by decide) (by decide), all 2 (by decide) (by decide),
    all 3 (by decide) (by decide), all 4 (by decide) (by decide),
    all 5 (by decide) (by decide), all 6 (by decide) (by decide),
    all 7 (by decide) (by decide), all 8 (by decide) (by decide)]
  decide

private theorem rotate_bit (w : BitVec 18) {a : Nat} (ha : a < 18) (r : Nat) :
    (w.rotateRight r).getLsbD a = w.getLsbD ((a + r) % 18) := by
  rw [BitVec.getLsbD_rotateRight]
  split
  · congr 1
    omega
  · rw [decide_eq_true ha, Bool.true_and]
    congr 1
    omega

private theorem legal_mask (f : Nat → Bool)
    (avoid : ∀ a : Fin 18, ∀ d, 1 ≤ d → d ≤ 9 →
      ¬ ∀ i : Fin 4, f ((a.val + i.val*d) % 18) = true) :
    ∀ d, 1 ≤ d → d ≤ 9 → noFour (maskOf f) d := by
  intro d hd hd'
  apply BitVec.eq_of_getLsbD_eq
  intro a ha
  simp only [BitVec.getLsbD_and, rotate_bit _ ha, get_mask _ ha,
    get_mask _ (Nat.mod_lt _ (by decide : 0 < 18))]
  rw [show (0 : BitVec 18).getLsbD a = false from BitVec.getLsbD_zero]
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true] at h
  apply avoid ⟨a, ha⟩ d hd hd'
  intro i
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases cases with h0 | h1 | h2 | h3
  · simpa [h0, Nat.mod_eq_of_lt ha] using h.1.1.1
  · simpa [h1] using h.1.1.2
  · simpa [h2] using h.1.2
  · simpa [h3] using h.2

private theorem check_large_support (f : Nat → Bool)
    (avoid : ∀ a : Fin 18, ∀ d, 1 ≤ d → d ≤ 9 →
      ¬ ∀ i : Fin 4, f ((a.val + i.val*d) % 18) = true)
    (test : List Bool → Bool) (budget : Nat)
    (size : 9 ≤ ((List.range 18).map f).count true + budget)
    (cert : checkPairs test 9 budget [] [] = true) : test ((List.range 18).map f) = true := by
  let xs := (List.range 9).map f
  let ys := (List.range 9).map (fun i => f (9+i))
  have split : (List.range 18).map f = xs ++ ys := by
    rw [show 18 = 9 + 9 by rfl, List.range_add, List.map_append, List.map_map]
    rfl
  have len : xs.length = ys.length := by simp [xs, ys]
  have dis : Disjoint xs ys := by
    intro a low
    by_cases ha : a < 9
    · have getlo : xs.getD a false = f a := by
        simp [xs, List.getD_eq_getElem?_getD, ha]
      have gethi : ys.getD a false = f (9+a) := by
        simp [ys, List.getD_eq_getElem?_getD, ha]
      rw [getlo] at low
      rw [gethi]
      apply Bool.eq_false_iff.mpr
      intro high
      apply avoid ⟨a, by omega⟩ 9 (by decide) (by decide)
      intro i
      have step : (a + i.val*9) % 18 = a ∨ (a + i.val*9) % 18 = 9+a := by omega
      rcases step with h | h <;> simp [h, low, high]
    · simp [ys, List.getD_eq_getElem?_getD, ha]
  rw [split, List.count_append] at size
  have enough : xs.length ≤ xs.count true + ys.count true + budget := by
    simpa [xs] using size
  have ck : checkPairs test xs.length budget [] [] = true := cert
  simpa only [List.reverse_nil, List.nil_append, ← split] using
    check_sound test xs ys [] [] budget len dis enough ck

/-- The cap on the cyclic 18-site subproblem, in ordinary cardinalities. -/
theorem cap18 (f : Nat → Bool)
    (avoid : ∀ a : Fin 18, ∀ d, 1 ≤ d → d ≤ 9 →
      ¬ ∀ i : Fin 4, f ((a.val + i.val*d) % 18) = true) :
    ((List.range 18).map f).count true ≤ 7 := by
  by_cases bounded : ((List.range 18).map f).count true ≤ 7
  · exact bounded
  · exfalso
    have bad := check_large_support f avoid passes 1 (by omega) all_pairs_checked
    simp only [passes_impossible f (legal_mask f avoid)] at bad
    contradiction

/-- The 18-site bound is attained. The residues use zero-based indexing. -/
def witness18 : List Nat := [9, 10, 12, 13, 15, 16, 17]

theorem witness18_attains : CyclicAt 18 9 witness18 ∧ witness18.length = 7 := by
  have checked : ∀ a : Fin 18, ∀ e : Fin 9,
      ¬ ∀ i : Fin 4, (a.val + i.val*(e.val+1)) % 18 ∈ witness18 := by decide +kernel
  refine ⟨⟨by decide, by decide, ?_⟩, rfl⟩
  intro a d hd hd'
  simpa only [show d - 1 + 1 = d by omega] using checked a ⟨d-1, by omega⟩

private def coset (r : Nat) := (List.range 18).map (fun t => r + 3*t)

/-- Membership function on the residue class r modulo three. -/
def cosetIndicator54 (s : List Nat) (r n : Nat) : Bool := decide (r + 3*n ∈ s)

private def group54 (s : List Nat) (r : Nat) :=
  (coset r).filter (fun x => decide (x ∈ s))

private theorem coset_legal {s : List Nat} (legal : CyclicAt 54 27 s) (r : Fin 3)
    (a : Fin 18) (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ 9) :
    ¬ ∀ i : Fin 4, cosetIndicator54 s r.val ((a.val + i.val*d) % 18) = true := by
  intro allIn
  apply legal.2.2 ⟨r.val + 3*a.val, by omega⟩ (3*d) (by omega) (by omega)
  intro i
  have h : r.val + 3 * ((a.val + i.val*d) % 18) ∈ s := of_decide_eq_true (allIn i)
  have eq : (r.val + 3*a.val + i.val*(3*d)) % 54 =
      r.val + 3 * ((a.val + i.val*d) % 18) := by
    rw [show i.val * (3*d) = 3 * (i.val*d) by ac_rfl]
    omega
  rwa [eq]

private theorem group_count (s : List Nat) (r : Nat) :
    ((List.range 18).map (cosetIndicator54 s r)).count true = (group54 s r).length := by
  simp [group54, coset, cosetIndicator54, List.count, ← List.countP_eq_length_filter,
    Function.comp_def]

private theorem group_bound {s : List Nat} (legal : CyclicAt 54 27 s) (r : Fin 3) :
    (group54 s r.val).length ≤ 7 := by
  simpa only [group_count] using cap18 _ (coset_legal legal r)

private theorem covered54 {s : List Nat} (legal : CyclicAt 54 27 s) :
    s.length ≤ (group54 s 0).length + (group54 s 1).length + (group54 s 2).length := by
  let occupied := fun x => decide (x ∈ s)
  let group := fun r => (coset r).filter occupied
  have sub : s ⊆ group 0 ++ group 1 ++ group 2 := by
    intro x hx
    have bound := legal.2.1 x hx
    have hi : x/3 < 18 := by omega
    have occ : occupied x = true := decide_eq_true hx
    have hm : x ∈ group (x%3) := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨x/3, List.mem_range.mpr hi, by omega⟩, occ⟩
    have rem : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
    rcases rem with h | h | h <;> simp only [h] at hm <;> simp [hm]
  have le := legal.1.length_le_of_subset sub
  simpa only [group, occupied, group54, List.length_append, Nat.add_assoc] using le

/-- At period 54 and cutoff 27, each of three disjoint classes has at most seven sites. -/
theorem period54_cap {s : List Nat} (legal : CyclicAt 54 27 s) : s.length ≤ 21 := by
  have a : (group54 s 0).length ≤ 7 := group_bound legal 0
  have b : (group54 s 1).length ≤ 7 := group_bound legal 1
  have c : (group54 s 2).length ≤ 7 := group_bound legal 2
  have cover := covered54 legal
  omega

/-- The units modulo 18 used in the affine action x ↦ ux + v. -/
def units18 : List Nat := [1, 5, 7, 11, 13, 17]

/-- The representatives share six residues and differ only in their seventh. -/
def orbitTails : List Nat := [8, 12, 15]

def affineSupport18 (tail u v : Nat) : List Nat :=
  ([0, 1, 2, 4, 5, 7, tail] : List Nat).map (fun x => (u*x+v)%18)

/-- The bit at x records membership of the residue x. -/
def affineMask18 (tail u v : Nat) : Nat :=
  (affineSupport18 tail u v).foldl (fun m x => m ||| (1 <<< x)) 0

def orbitMasks18 : List Nat :=
  orbitTails.flatMap (fun t => units18.flatMap (fun u =>
    (List.range 18).map (fun v => affineMask18 t u v)))

def supportMask18 (f : Nat → Bool) : Nat :=
  (BitVec.ofBoolListLE ((List.range 18).map f)).toNat

private def classified (xs : List Bool) : Bool :=
  passes xs || orbitMasks18.contains (BitVec.ofBoolListLE xs).toNat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem all_seven_classified : checkPairs classified 9 2 [] [] = true := by decide +kernel

/-- Equality cases in the 18-site lemma fall in three affine families. -/
theorem cap18_equality_cases (f : Nat → Bool)
    (avoid : ∀ a : Fin 18, ∀ d, 1 ≤ d → d ≤ 9 →
      ¬ ∀ i : Fin 4, f ((a.val + i.val*d) % 18) = true)
    (size : ((List.range 18).map f).count true = 7) :
    ∃ t ∈ orbitTails, ∃ u ∈ units18, ∃ v < 18, supportMask18 f = affineMask18 t u v := by
  have found := check_large_support f avoid classified 2 (by omega) all_seven_classified
  simp only [classified, passes_impossible f (legal_mask f avoid), Bool.false_or,
    List.contains_iff_mem] at found
  change supportMask18 f ∈ orbitMasks18 at found
  simp only [orbitMasks18, List.mem_flatMap, List.mem_map, List.mem_range] at found
  obtain ⟨t, ht, u, hu, v, hv, eq⟩ := found
  exact ⟨t, ht, u, hu, v, hv, eq.symm⟩

/-- Any 19-site counterexample contains a seven-site residue class belonging to
one of the three affine families. This theorem includes the casuistic reduction;
the interactions between different residue classes are a separate check. -/
theorem period54_counterexample_class {s : List Nat} (legal : CyclicAt 54 27 s)
    (many : 19 ≤ s.length) :
    ∃ r : Fin 3, ∃ t ∈ orbitTails, ∃ u ∈ units18, ∃ v < 18,
      supportMask18 (cosetIndicator54 s r.val) = affineMask18 t u v := by
  have choose : ∃ r : Fin 3, (group54 s r.val).length = 7 := by
    have a : (group54 s 0).length ≤ 7 := group_bound legal 0
    have b : (group54 s 1).length ≤ 7 := group_bound legal 1
    have c : (group54 s 2).length ≤ 7 := group_bound legal 2
    have cover := covered54 legal
    by_cases h0 : (group54 s 0).length = 7
    · exact ⟨0, h0⟩
    by_cases h1 : (group54 s 1).length = 7
    · exact ⟨1, h1⟩
    exact ⟨2, show (group54 s 2).length = 7 by omega⟩
  obtain ⟨r, size⟩ := choose
  exact ⟨r, cap18_equality_cases _ (coset_legal legal r) (by rwa [group_count])⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
/-- The three parameter families have 108 different masks apiece, with no overlaps. -/
theorem distinct_affine_masks : orbitMasks18.length = 324 ∧ orbitMasks18.Nodup := by decide +kernel



/-- The six displayed multipliers are precisely the invertible residues. -/
theorem units18_complete : ∀ u : Fin 18, u.val ∈ units18 ↔ Nat.gcd u.val 18 = 1 := by
  decide +kernel

/-- A mask with seven occupied sites avoiding all four-term steps through nine. -/
def validSevenMask (m : Nat) : Bool :=
  let w := BitVec.ofNat 18 m
  decide (w.cpop = 7) && (List.range 9).all (fun d => decide (noFour w (d+1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
/-- Every one of the listed masks has seven occupied bits and avoids all nine steps. -/
theorem affine_masks_attain : orbitMasks18.all validSevenMask = true := by decide +kernel

/-- An explicit 18-site support on the 54-cycle. -/
def witness54 : List Nat := [0, 1, 2, 4, 5, 7, 8, 13, 14, 16, 17, 23, 25, 30, 33, 36, 38, 51]

/-- The 18-site witness works for all nonzero residue steps. -/
theorem witness54_attains : CyclicAt 54 53 witness54 ∧ witness54.length = 18 := by
  have checked : ∀ a : Fin 54, ∀ e : Fin 53,
      ¬ ∀ i : Fin 4, (a.val + i.val*(e.val+1)) % 54 ∈ witness54 := by decide +kernel
  refine ⟨⟨by decide, by decide, ?_⟩, rfl⟩
  intro a d hd hd'
  simpa only [show d - 1 + 1 = d by omega] using checked a ⟨d-1, by omega⟩

/-- A four-term progression can be read in reverse. Once half of the positive
residues have been forbidden on the 54-cycle, all the others are redundant. -/
theorem period54_cutoff_equiv {D : Nat} (lo : 27 ≤ D) (hi : D ≤ 53) (s : List Nat) :
    CyclicAt 54 D s ↔ CyclicAt 54 27 s := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun a d hd hd' => h.2.2 a d hd (Nat.le_trans hd' lo)⟩
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    intro a d pos leD
    by_cases small : d ≤ 27
    · exact h.2.2 a d pos small
    · intro allIn
      let start : Fin 54 := ⟨(a.val + 3*d)%54, Nat.mod_lt _ (by decide)⟩
      apply h.2.2 start (54-d) (by omega) (by omega)
      intro i
      have eq : (start.val+i.val*(54-d))%54 = (a.val+(3-i.val)*d)%54 := by
        have split : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
        rcases split with h0 | h1 | h2 | h3 <;> simp [start, *] <;> omega
      rw [eq]
      exact allIn ⟨3-i.val, by omega⟩

end Cutoff27Period54
