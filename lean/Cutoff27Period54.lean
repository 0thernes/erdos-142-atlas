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
private def checkPairs : Nat → Nat → List Bool → List Bool → Bool
  | 0, _, left, right => passes (left.reverse ++ right.reverse)
  | n+1, budget, left, right =>
    checkPairs n budget (true::left) (false::right) &&
    checkPairs n budget (false::left) (true::right) &&
    (budget == 0 || checkPairs n (budget-1) (false::left) (false::right))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem all_pairs_checked : checkPairs 9 1 [] [] = true := by decide +kernel

private theorem check_sound (xs ys left right : List Bool) (budget : Nat)
    (len : xs.length = ys.length) (dis : Disjoint xs ys)
    (enough : xs.length ≤ xs.count true + ys.count true + budget)
    (check : checkPairs xs.length budget left right = true) :
    passes ((left.reverse ++ xs) ++ (right.reverse ++ ys)) = true := by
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

/-- The cap on the cyclic 18-site subproblem, in ordinary cardinalities. -/
theorem cap18 (f : Nat → Bool)
    (avoid : ∀ a : Fin 18, ∀ d, 1 ≤ d → d ≤ 9 →
      ¬ ∀ i : Fin 4, f ((a.val + i.val*d) % 18) = true) :
    ((List.range 18).map f).count true ≤ 7 := by
  have legal (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ 9) : noFour (maskOf f) d := by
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
  by_cases bounded : ((List.range 18).map f).count true ≤ 7
  · exact bounded
  · exfalso
    have enough : xs.length ≤ xs.count true + ys.count true + 1 := by
      rw [split, List.count_append] at bounded
      have : xs.length = 9 := by simp [xs]
      omega
    have ck : checkPairs xs.length 1 [] [] = true := all_pairs_checked
    have bad := check_sound xs ys [] [] 1 len dis enough ck
    simp only [List.reverse_nil, List.nil_append, ← split, passes_impossible f legal] at bad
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

/-- At period 54 and cutoff 27, each residue class modulo 3 has at most
seven occupied sites. Only the original support and its legality are inputs. -/
theorem period54_cap {s : List Nat} (legal : CyclicAt 54 27 s) : s.length ≤ 21 := by
  let occupied := fun x => decide (x ∈ s)
  have groupBound (r : Fin 3) : ((coset r.val).filter occupied).length ≤ 7 := by
    let f := fun n => occupied (r.val + 3*n)
    have avoid (a : Fin 18) (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ 9) :
        ¬ ∀ i : Fin 4, f ((a.val + i.val*d) % 18) = true := by
      intro allIn
      apply legal.2.2 ⟨r.val + 3*a.val, by omega⟩ (3*d) (by omega) (by omega)
      intro i
      have h : r.val + 3 * ((a.val + i.val*d) % 18) ∈ s := of_decide_eq_true (allIn i)
      have eq : (r.val + 3*a.val + i.val*(3*d)) % 54 =
          r.val + 3 * ((a.val + i.val*d) % 18) := by
        rw [show i.val * (3*d) = 3 * (i.val*d) by ac_rfl]
        omega
      rwa [eq]
    have bound := cap18 f avoid
    simpa [coset, f, List.count, ← List.countP_eq_length_filter, Function.comp_def] using bound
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
  have h0 := groupBound 0
  have h1 := groupBound 1
  have h2 := groupBound 2
  simp only [List.length_append] at le
  change s.length ≤ (group 0).length + (group 1).length + (group 2).length at le
  change (group 0).length ≤ 7 at h0
  change (group 1).length ≤ 7 at h1
  change (group 2).length ≤ 7 at h2
  omega

end Cutoff27Period54
