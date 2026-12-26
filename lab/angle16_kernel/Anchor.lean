import Lasserre3Theory

/-!
Three squares and orbit compression for a cyclic degree-three upper bound.
The columns and witnesses may be arbitrary. Every use of a cycle, a forbidden
product or an orbit representative is checked. No completeness of a list of
orbits, invariance of the original moments, or assumption about the search
algorithm is needed.
-/

set_option autoImplicit false
open Lasserre3CyclicSOS
namespace Angle16.Anchor

structure Atom where
  mask : Nat
  c : Int
  d : Int
  e : Int
  deriving DecidableEq

structure Block where
  first : Atom
  more : List Atom
  trace : List PairWit
  totals : List Int

def Block.cols (b : Block) : List Atom := b.first :: b.more

def coeff (W : Int) (a b : Atom) : Int := W * (a.c * b.c + a.d * b.d) + a.e * b.e

def entry (W : Int) (μ : Nat → Int) (a b : Atom) : Int :=
  coeff W a b * μ (a.mask ||| b.mask)

def row (W : Int) (μ : Nat → Int) (cs : List Atom) (a : Atom) : Int :=
  sumList cs (entry W μ a)

def quad (μ : Nat → Int) (cs : List Atom) (f : Atom → Int) : Int :=
  sumList cs (fun a => sumList cs (fun b => f a * f b * μ (a.mask ||| b.mask)))

theorem quad_nonneg {p : Nat} {D : Int} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) {cs : List Atom}
    (hc : ∀ a ∈ cs, isSubP p a.mask ∧ popcountP p a.mask ≤ 3) (f : Atom → Int) :
    0 ≤ quad μ cs f := by
  have hs := hμ.sos (cs.map (fun a => (f a, a.mask))) (by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact hc a ha)
  simpa only [sumList_map, quad] using hs

theorem three_squares {p : Nat} {D W : Int} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) (hw : 0 ≤ W) {cs : List Atom}
    (hc : ∀ a ∈ cs, isSubP p a.mask ∧ popcountP p a.mask ≤ 3) :
    0 ≤ sumList cs (row W μ cs) := by
  have eq : sumList cs (row W μ cs) =
      W * (quad μ cs Atom.c + quad μ cs Atom.d) + quad μ cs Atom.e := by
    unfold row entry coeff quad
    simp only [Int.add_mul, Int.mul_assoc, sumList_add, sumList_mul_left, Int.mul_add]
  rw [eq]
  exact Int.add_nonneg (Int.mul_nonneg hw (Int.add_nonneg
    (quad_nonneg hμ hc Atom.c) (quad_nonneg hμ hc Atom.d))) (quad_nonneg hμ hc Atom.e)

def turn (p : Nat) (inv : List Nat) (h : Nat) (a : Atom) : Atom :=
  {a with mask := affMap p (inv.getD h 0) 0 a.mask}

def cycles (p : Nat) (inv : List Nat) (h : Nat) (b : Block) : Bool :=
  decide (b.cols.map (turn p inv h) = b.more ++ [b.first])

def Invariant (p : Nat) (inv : List Nat) (μ : Nat → Int) : Prop :=
  ∀ a b S, 1 ≤ a → a < p → μ (affMap p (inv.getD a 0) b S) = μ S

theorem row_turn {p h : Nat} {inv : List Nat} {μ : Nat → Int} {bs : List Block}
    (hi : Invariant p inv μ) (h1 : 1 ≤ h) (h2 : h < p)
    (hbs : bs.all (cycles p inv h) = true) (W : Int) (a : Atom) :
    row W μ (bs.flatMap Block.cols) (turn p inv h a) =
    row W μ (bs.flatMap Block.cols) a := by
  unfold row
  rw [sumList_flatMap, sumList_flatMap]
  apply sumList_congr
  intro b hb
  have rot := of_decide_eq_true (List.all_eq_true.mp hbs b hb)
      (p := b.cols.map (turn p inv h) = b.more ++ [b.first])
  have perm (f : Atom → Int) :
      sumList b.cols f = sumList (b.cols.map (turn p inv h)) f := by
    rw [rot, sumList_append, Block.cols, sumList_cons, sumList_cons, sumList_nil]
    omega
  rw [perm, sumList_map]
  apply sumList_congr
  intro x _
  unfold entry coeff turn
  simp only [← affMap_or, hi h 0 _ h1 h2]

theorem cycle_const {α : Type} (T : α → α) (f : α → Int)
    (hf : ∀ x, f (T x) = f x) (x z : α) (xs : List α)
    (h : (x :: xs).map T = xs ++ [z]) :
    ∀ a ∈ x :: xs, f a = f x := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact (ih y h.2 a ha).trans ((congrArg f h.1.symm).trans (hf x))

theorem collapse {p h : Nat} {inv : List Nat} {μ : Nat → Int} {bs : List Block}
    (hi : Invariant p inv μ) (h1 : 1 ≤ h) (h2 : h < p)
    (hbs : bs.all (cycles p inv h) = true) (W : Int) :
    sumList (bs.flatMap Block.cols) (row W μ (bs.flatMap Block.cols)) =
    sumList bs (fun b => (b.cols.length : Int) *
      row W μ (bs.flatMap Block.cols) b.first) := by
  rw [sumList_flatMap]
  apply sumList_congr
  intro b hb
  rw [← sumList_const]
  apply sumList_congr
  exact cycle_const (turn p inv h) _ (row_turn hi h1 h2 hbs W) b.first b.first b.more
    (of_decide_eq_true (List.all_eq_true.mp hbs b hb))

/-- A single exceptional coefficient, including the endpoint of a range. -/
theorem delta (n k : Nat) (v : Nat → Int) (d : Int) (hk : k < n) :
    sumList (List.range n) (fun j => (if j = k then d else 0) * v j) = d * v k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, sumList_append, sumList_cons, sumList_nil]
    by_cases e : n = k
    · subst k
      have z : sumList (List.range n) (fun j => (if j = n then d else 0) * v j) = 0 := by
        apply sumList_eq_zero
        intro j hj
        simp only [ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hj)), Int.zero_mul]
      simp [z]
    · simp [e,ih (by omega)]

def value (reps : List Nat) (μ : Nat → Int) (t : ITrie2) : Int :=
  sumList (List.range reps.length) (fun j => t.get j * μ (reps.getD j 0))

theorem value_add (reps : List Nat) (μ : Nat → Int) (t : ITrie2) (k : Nat) (d : Int)
    (hs : reps.length ≤ 1024) (hk : k < reps.length) :
    value reps μ (t.add k d) = d * μ (reps.getD k 0) + value reps μ t := by
  have s (j : Nat) : (t.add k d).get j = (if j = k then d else 0) + t.get j := by
    rw [ITrie2.get_add _ _ _ _ (by omega)]
    split <;> omega
  unfold value
  simp only [s, Int.add_mul, sumList_add]
  rw [delta reps.length k (fun j => μ (reps.getD j 0)) d hk]

def record (t : ITrie2) (d : Int) : PairWit → ITrie2
  | .ap3 _ _ _ => t
  | .orb _ _ k => t.add k d

/-- The two witness cases mirror checkPairWit in Lasserre3Theory. -/
theorem record_sound {p : Nat} {D : Int} {inv reps : List Nat} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) (hi : Invariant p inv μ)
    (hs : reps.length ≤ 1024) (t : ITrie2) (d : Int) (s : Nat) (w : PairWit)
    (hw : checkPairWit p inv reps s w = true) :
    value reps μ (record t d w) = d * μ s + value reps μ t := by
  cases w with
  | ap3 a b c =>
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hab⟩,hac⟩,hbc⟩,hap⟩,h1⟩,h2⟩,h3⟩ := hw
    rw [hμ.ap3_zero s ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hap,h1,h2,h3⟩, Int.mul_zero, Int.zero_add]
    rfl
  | orb a b k =>
    simp only [checkPairWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨ha,hp⟩,_⟩,hk⟩,he⟩ := hw
    rw [record, value_add _ _ _ _ _ hs hk, ← he, hi a b s ha hp]

def estimate (p : Nat) (inv reps : List Nat) (W : Int) (a : Atom) :
    List Atom → List PairWit → Option ITrie2
  | [], [] => some .empty
  | b :: cs, w :: ws =>
    if checkPairWit p inv reps (a.mask ||| b.mask) w then
      (estimate p inv reps W a cs ws).map (fun t => record t (coeff W a b) w)
    else none
  | _, _ => none

theorem estimate_sound {p : Nat} {D : Int} {inv reps : List Nat} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) (hi : Invariant p inv μ)
    (hs : reps.length ≤ 1024) (W : Int) (a : Atom) (cs : List Atom)
    (ws : List PairWit) (t : ITrie2) (he : estimate p inv reps W a cs ws = some t) :
    row W μ cs a = value reps μ t := by
  induction cs generalizing ws t with
  | nil =>
    cases ws <;> simp [estimate] at he
    subst t
    simp only [row, sumList_nil, value, ITrie2.get_empty, Int.zero_mul, sumList_zero]
  | cons b cs ih =>
    cases ws with
    | nil => simp [estimate] at he
    | cons w ws =>
      rw [estimate] at he
      split at he
      next hw =>
        cases et : estimate p inv reps W a cs ws with
        | none => simp [et] at he
        | some u =>
          simp [et] at he
          subst t
          rw [record_sound hμ hi hs u _ _ _ hw, ← ih ws u et]
          rfl
      next => contradiction

def checkRow (p : Nat) (inv reps : List Nat) (W : Int) (cs : List Atom) (b : Block) : Bool :=
  match estimate p inv reps W b.first cs b.trace with
  | none => false
  | some t => (List.range reps.length).map t.get == b.totals

theorem row_checked {p : Nat} {D W : Int} {inv reps : List Nat} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) (hi : Invariant p inv μ)
    (hs : reps.length ≤ 1024) {cs : List Atom} (b : Block)
    (hc : checkRow p inv reps W cs b = true) :
    row W μ cs b.first =
      sumList (List.range reps.length) (fun j => b.totals.getD j 0 * μ (reps.getD j 0)) := by
  unfold checkRow at hc
  split at hc
  next => contradiction
  next t ht =>
    rw [estimate_sound hμ hi hs W b.first cs b.trace t ht, ← beq_iff_eq.mp hc]
    apply sumList_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [list_getD_eq_getElem _ j (0 : Int) (by simp [hj']), List.getElem_map, List.getElem_range]

def total (bs : List Block) (j : Nat) : Int :=
  sumList bs (fun b => (b.cols.length : Int) * b.totals.getD j 0)

theorem regroup {p : Nat} {D W : Int} {inv reps : List Nat} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) (hi : Invariant p inv μ)
    (hs : reps.length ≤ 1024) (bs : List Block)
    (hr : bs.all (checkRow p inv reps W (bs.flatMap Block.cols)) = true) :
    sumList bs (fun b => (b.cols.length : Int) * row W μ (bs.flatMap Block.cols) b.first) =
    sumList (List.range reps.length) (fun j => total bs j * μ (reps.getD j 0)) := by
  unfold total
  simp only [← sumList_mul_right]
  rw [sumList_swap (List.range reps.length) bs]
  apply sumList_congr
  intro b hb
  rw [row_checked hμ hi hs b (List.all_eq_true.mp hr b hb)]
  simp only [Int.mul_assoc, sumList_mul_left]

def target (p : Nat) (N Q : Int) (j : Nat) : Int :=
  (if j = 0 then N * N else 0) + (if j = 1 then -(N * Q * p) else 0)

def targets (p : Nat) (reps : List Nat) (N Q : Int) (bs : List Block) : Bool :=
  (reps.getD 0 0 == 0) && (reps.getD 1 0 == 1) && decide (2 ≤ reps.length) &&
    (List.range reps.length).all (fun j =>
      isSubPB p (reps.getD j 0) && decide (popcountP p (reps.getD j 0) ≤ 6) &&
      decide (total bs j ≤ target p N Q j))

theorem limit {p : Nat} {D N Q : Int} {reps : List Nat} {μ : Nat → Int}
    (hμ : CyclicLasserrePos p 3 D μ) (bs : List Block)
    (ht : targets p reps N Q bs = true) :
    sumList (List.range reps.length) (fun j => total bs j * μ (reps.getD j 0)) ≤
      N * N * D + -(N * Q * p) * μ 1 := by
  simp only [targets, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨⟨hz,ho⟩,hl⟩,hb⟩ := ht
  apply Int.le_trans (b := sumList (List.range reps.length)
    (fun j => target p N Q j * μ (reps.getD j 0)))
  · apply sumList_le
    intro j hj
    obtain ⟨⟨hsub,hcard⟩,hle⟩ := hb j hj
    exact Int.mul_le_mul_of_nonneg_right hle
      (hμ.bounds _ (isSubP_of_isSubPB hsub) hcard).1
  · simp only [target,Int.add_mul,sumList_add]
    rw [delta _ 0 (fun j => μ (reps.getD j 0)) _ (by omega),
        delta _ 1 (fun j => μ (reps.getD j 0)) _ (by omega), hz, ho, hμ.norm]
    exact Int.le_refl _

def shape (p h : Nat) (inv reps : List Nat) (W N : Int) (bs : List Block) : Bool :=
  checkPrimeInv p inv && decide (1 ≤ h) && decide (h < p) && decide (reps.length ≤ 1024) &&
  decide (0 ≤ W) && decide (0 < N) && bs.all (cycles p inv h) &&
  (bs.flatMap Block.cols).all (fun a => isSubPB p a.mask && decide (popcountP p a.mask ≤ 3))

theorem cancel (N Q D x m p u : Int) (hn : 0 < N) (hm : 0 < m)
    (ho : p * u = m * x)
    (h : 0 ≤ N * N * (m * D) + -(N * Q * p) * u) : Q * x ≤ N * D := by
  have e : N * m * (N * D - Q * x) = N * N * (m * D) + -(N * Q * p) * u := by
    rw [Int.neg_mul, Int.mul_assoc (N * Q) p u, ho]
    grind
  apply Int.le_of_not_gt
  intro he
  have hlt := Int.mul_neg_of_pos_of_neg (Int.mul_pos hn hm) (show N * D - Q * x < 0 by omega)
  omega

theorem upper {p h : Nat} {inv reps : List Nat} {N Q W : Int} {bs : List Block}
    (hc : shape p h inv reps W N bs = true) (ht : targets p reps N Q bs = true)
    (hr : bs.all (checkRow p inv reps W (bs.flatMap Block.cols)) = true)
    (D : Int) (μ : Nat → Int) (hμ : CyclicLasserrePos p 3 D μ) :
    Q * sumList (List.range p) (fun i => μ (1 <<< i)) ≤ N * D := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,h1⟩,h2⟩,hs⟩,hw⟩,hn⟩,hb⟩,ha⟩ := hc
  have hp := checkPrimeInv_sound p inv hc
  have hm : (0 : Int) < ((p - 1) * p : Nat) := by
    have := hp.p_ge
    have ht : 0 < (p - 1) * p := Nat.mul_pos (by omega) (by omega)
    omega
  have hν := aglAvg_feasible hp hμ
  have hi : Invariant p inv (aglAvg p inv μ) := aglAvg_inv hp μ
  have pos := three_squares hν hw (cs := bs.flatMap Block.cols) (by
    intro a hmem
    have he := List.all_eq_true.mp ha a hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact ⟨isSubP_of_isSubPB he.1,he.2⟩)
  rw [collapse hi h1 h2 hb W, regroup hν hi hs bs hr] at pos
  exact cancel _ _ _ _ _ _ _ hn hm (aglAvg_obj hp μ) (Int.le_trans pos (limit hν bs ht))

end Angle16.Anchor
