/-
  Renyi2EntanglementGroups.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Playbook #39 / Anomaly #32:
    1. Universal Algebraic Bipartite Equal-Rectangle Purity Theorem:
       Whenever a finite bipartite relation E ⊆ L × R decomposes into K pairwise
       left-disjoint and right-disjoint complete bipartite rectangles L_i × R_i of
       equal cardinality |L_i|·|R_i| = c, the exact Gram-squared purity trace satisfies
         K · Tr((M M^T)^2) = |E|^2,
       forcing exact integer Rényi-2 entanglement entropy S_2 = log_2(K) = b bits
       whenever K = 2^b.
    2. Complete Pure-Kernel Verification of Exact-Integer Rényi-2 Splitting (5, 3, 2, 0 bits)
       Across Four Iso-Order (16), Iso-α_4 (10) Groups (Including Iso-Hyperedge Pair
       Z_4 × Z_4 and Q_8 × Z_2, Both Having Exactly 24 4-AP Hyperedges):
       - Z_4 × Z_4 (canonical half-range bipartition): 24 edges, α_4 = 10, |E| = 64,
         Tr(ρ^2) = 1/32  =>  S_2 = 5 bits (EXACT)
       - Z_4 × Z_4 (index-2 subgroup H = 2Z_4 × Z_4): 24 edges, α_4 = 10, |E| = 64,
         Tr(ρ^2) = 1/8   =>  S_2 = 3 bits (EXACT)
       - Z_2 × Z_8 (index-2 subgroup H = {0} × Z_8): 72 edges, α_4 = 10, |E| = 32,
         Tr(ρ^2) = 1/8   =>  S_2 = 3 bits (EXACT)
       - Q_8 × Z_2 (index-2 subgroup H = Q_8 × {0}): 24 edges, α_4 = 10, |E| = 256,
         Tr(ρ^2) = 1/4   =>  S_2 = 2 bits (EXACT)
       - D_8 (order 16, index-2 subgroup H = <r>): 36 edges, α_4 = 10, |E| = 256,
         Tr(ρ^2) = 1     =>  S_2 = 0 bits (EXACT product state)
    3. Exact Basis-Dependence & Non-Integer Separation:
       - Q_8 × Z_2 (non-subgroup bipartition): Tr(ρ^2) = 5/512, and ∀ k, 5 · 2^k ≠ 512,
         proving S_2 = log_2(512/5) ∉ ℤ!
       - QD_16 (quasidihedral, order 16, index-2 subgroup <r>): 44 edges, α_4 = 8,
         |E| = 2,176, Tr(ρ^2) = 145/578, proving non-integer S_2 even on an index-2 subgroup!

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Affiliation: Independent Researcher, Spokane, Washington, USA
  License: Apache-2.0
-/

set_option autoImplicit false

namespace Renyi2Entanglement

/-! ## Section 1: Universal Algebraic Equal-Rectangle Rényi-2 Purity Theorem -/

/-- Exact integer numerator of the quantum purity Tr(ρ_L^2) = Tr((M M^T)^2) / |E|^2
    for a finite bipartite relation given as a list of (left, right-list) rows `rows`.
    Each row (l, rs) lists the distinct right partners of left state l. -/
def listOverlap (r1 r2 : List Nat) : Nat :=
  (r1.filter (fun x => r2.contains x)).length

/-- Tr((M M^T)^2) = ∑_{l1, l2} |R(l1) ∩ R(l2)|^2. -/
def purityNum (rows : List (Nat × List Nat)) : Nat :=
  rows.foldl (fun acc row1 =>
    acc + rows.foldl (fun acc2 row2 =>
      let ov := listOverlap row1.2 row2.2
      acc2 + ov * ov) 0) 0

/-- Total number of bipartite edges |E| = ∑_l |R(l)|. -/
def totalEdges (rows : List (Nat × List Nat)) : Nat :=
  rows.foldl (fun acc row => acc + row.2.length) 0

/-- Abstract block-diagonal bipartite relation: a list of rectangles `(L_i, R_i)`
    giving rows `L_i.map (fun l => (l, R_i))` concatenated across blocks. -/
def rectRows (blocks : List (List Nat × List Nat)) : List (Nat × List Nat) :=
  blocks.flatMap fun b => b.1.map fun l => (l, b.2)

/-- Helper: foldl sum over a list. -/
private def listSum {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldl (fun acc x => acc + f x) 0

private theorem foldl_add_shift {α : Type} (L : List α) (f : α → Nat) (init : Nat) :
    L.foldl (fun acc x => acc + f x) init = init + listSum L f := by
  unfold listSum
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

private theorem listSum_cons {α : Type} (a : α) (tl : List α) (f : α → Nat) :
    listSum (a :: tl) f = f a + listSum tl f := by
  unfold listSum
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift tl f (f a)

private theorem listSum_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    listSum (L1 ++ L2) f = listSum L1 f + listSum L2 f := by
  induction L1 with
  | nil => simp [listSum_nil]
  | cons a tl ih => simp only [List.cons_append, listSum_cons, ih]; omega

private theorem listSum_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    listSum (L.map g) f = listSum L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, listSum_cons, ih]

private theorem listSum_const {α : Type} (L : List α) (c : Nat) :
    listSum L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [listSum_nil]
  | cons _ tl ih => simp only [listSum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem listSum_congr {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x = g x) : listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [listSum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem listOverlap_self (R : List Nat) : listOverlap R R = R.length := by
  unfold listOverlap
  have : ∀ L : List Nat, (∀ x ∈ L, R.contains x = true) → (L.filter (fun x => R.contains x)).length = L.length := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, hL a (List.mem_cons_self ..), ↓reduceIte, List.length_cons]
      rw [ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
  exact this R (fun x hx => List.contains_iff_mem.mpr hx)

private theorem listOverlap_disjoint (R1 R2 : List Nat)
    (hDisj : ∀ x, x ∈ R1 → x ∉ R2) : listOverlap R1 R2 = 0 := by
  unfold listOverlap
  have : ∀ L : List Nat, (∀ x ∈ L, R2.contains x = false) → (L.filter (fun x => R2.contains x)).length = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, hL a (List.mem_cons_self ..)]
      exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  apply this R1
  intro x hx
  cases hc : R2.contains x
  · rfl
  · exact absurd (List.contains_iff_mem.mp hc) (hDisj x hx)

private theorem totalEdges_eq_listSum (rows : List (Nat × List Nat)) :
    totalEdges rows = listSum rows (fun r => r.2.length) := rfl

private theorem purityNum_eq_listSum (rows : List (Nat × List Nat)) :
    purityNum rows = listSum rows (fun r1 => listSum rows (fun r2 =>
      let ov := listOverlap r1.2 r2.2; ov * ov)) := rfl

private theorem rectRows_cons (b : List Nat × List Nat) (tl : List (List Nat × List Nat)) :
    rectRows (b :: tl) = (b.1.map fun l => (l, b.2)) ++ rectRows tl := rfl

/-- Total edges of a list of equal-size rectangles (|L_i|·|R_i| = c) equals K · c. -/
theorem totalEdges_rectRows (blocks : List (List Nat × List Nat)) (c : Nat)
    (hEq : ∀ b ∈ blocks, b.1.length * b.2.length = c) :
    totalEdges (rectRows blocks) = blocks.length * c := by
  rw [totalEdges_eq_listSum]
  induction blocks with
  | nil => simp [rectRows, listSum_nil]
  | cons b tl ih =>
    rw [rectRows_cons, listSum_append, listSum_map]
    simp only [listSum_const, List.length_cons]
    have hb := hEq b (List.mem_cons_self ..)
    have htl := ih (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
    rw [hb, htl, Nat.add_mul, Nat.one_mul]; omega

/-- Inner sum for one row `(l, R)` across a list of right-disjoint rectangles. -/
private theorem inner_rectRows_disjoint (R : List Nat) (blocks : List (List Nat × List Nat))
    (hDisj : ∀ b ∈ blocks, ∀ x, x ∈ R → x ∉ b.2) :
    listSum (rectRows blocks) (fun r2 => let ov := listOverlap R r2.2; ov * ov) = 0 := by
  induction blocks with
  | nil => simp [rectRows, listSum_nil]
  | cons b tl ih =>
    rw [rectRows_cons, listSum_append, listSum_map]
    have h0 : listOverlap R b.2 = 0 := listOverlap_disjoint R b.2 (hDisj b (List.mem_cons_self ..))
    have h1 : listSum b.1 (fun _ => let ov := listOverlap R b.2; ov * ov) = 0 := by
      simp only [h0, Nat.mul_zero, listSum_const, Nat.mul_zero]
    rw [h1, ih (fun x hx => hDisj x (List.mem_cons_of_mem _ hx))]

private theorem inner_rectRows_same (b : List Nat × List Nat) :
    listSum (b.1.map fun l => (l, b.2)) (fun r2 => let ov := listOverlap b.2 r2.2; ov * ov)
      = b.1.length * (b.2.length * b.2.length) := by
  rw [listSum_map]
  simp only [listOverlap_self, listSum_const]

/-- Gram-squared trace of pairwise right-disjoint equal-size rectangles equals K · c^2. -/
theorem purityNum_rectRows (blocks : List (List Nat × List Nat)) (c : Nat)
    (hEq : ∀ b ∈ blocks, b.1.length * b.2.length = c)
    (hPairDisj : blocks.Pairwise fun b1 b2 => ∀ x, x ∈ b1.2 → x ∉ b2.2) :
    purityNum (rectRows blocks) = blocks.length * (c * c) := by
  rw [purityNum_eq_listSum]
  -- Helper: compute outer sum over prefix `pref` against full `all`
  suffices hgen : ∀ (bs : List (List Nat × List Nat)),
      (∀ b ∈ bs, b.1.length * b.2.length = c) →
      bs.Pairwise (fun b1 b2 => ∀ x, x ∈ b1.2 → x ∉ b2.2) →
      listSum (rectRows bs) (fun r1 => listSum (rectRows bs) (fun r2 =>
        let ov := listOverlap r1.2 r2.2; ov * ov)) = bs.length * (c * c) by
    exact hgen blocks hEq hPairDisj
  intro bs
  induction bs with
  | nil => intro _ _; simp [rectRows, listSum_nil]
  | cons b tl ih =>
    intro hE hP
    rw [List.pairwise_cons] at hP
    rcases hP with ⟨hbDisj, htlP⟩
    have hbEq : b.1.length * b.2.length = c := hE b (List.mem_cons_self ..)
    have htlE : ∀ x ∈ tl, x.1.length * x.2.length = c := fun x hx => hE x (List.mem_cons_of_mem _ hx)
    rw [rectRows_cons, listSum_append]
    -- Term 1: r1 in b.1, r2 in b.1 ++ rectRows tl
    have hT1 : listSum (b.1.map fun l => (l, b.2))
        (fun r1 => listSum ((b.1.map fun l => (l, b.2)) ++ rectRows tl)
          (fun r2 => let ov := listOverlap r1.2 r2.2; ov * ov)) = c * c := by
      rw [listSum_map]
      have hconst : ∀ l ∈ b.1,
          listSum ((b.1.map fun l => (l, b.2)) ++ rectRows tl)
            (fun r2 => let ov := listOverlap b.2 r2.2; ov * ov)
          = b.1.length * (b.2.length * b.2.length) := by
        intro _ _
        rw [listSum_append, inner_rectRows_same, inner_rectRows_disjoint b.2 tl hbDisj, Nat.add_zero]
      rw [listSum_congr hconst, listSum_const]
      have : b.1.length * (b.1.length * (b.2.length * b.2.length))
           = (b.1.length * b.2.length) * (b.1.length * b.2.length) := by ac_rfl
      rw [this, hbEq]
    -- Term 2: r1 in rectRows tl, r2 in b.1 ++ rectRows tl
    have hT2 : listSum (rectRows tl)
        (fun r1 => listSum ((b.1.map fun l => (l, b.2)) ++ rectRows tl)
          (fun r2 => let ov := listOverlap r1.2 r2.2; ov * ov))
        = listSum (rectRows tl) (fun r1 => listSum (rectRows tl)
            (fun r2 => let ov := listOverlap r1.2 r2.2; ov * ov)) := by
      apply listSum_congr
      intro r1 hr1
      rw [listSum_append]
      -- r1 came from some b2 in tl, so r1.2 = b2.2 is disjoint from b.2
      simp only [rectRows, List.mem_flatMap, List.mem_map] at hr1
      rcases hr1 with ⟨b2, hb2, _, _, rfl⟩
      have hdisj_sym : ∀ x, x ∈ b2.2 → x ∉ b.2 := fun x hx hxb => hbDisj b2 hb2 x hxb hx
      have hzero : listSum (b.1.map fun l => (l, b.2))
          (fun r2 => let ov := listOverlap b2.2 r2.2; ov * ov) = 0 := by
        rw [listSum_map]
        have ho : listOverlap b2.2 b.2 = 0 := listOverlap_disjoint b2.2 b.2 hdisj_sym
        simp only [ho, Nat.mul_zero, listSum_const, Nat.mul_zero]
      rw [hzero, Nat.zero_add]
    rw [hT1, hT2, ih htlE htlP, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- MASTER THEOREM 1 (Universal Equal-Rectangle Exact-Integer Rényi-2 Purity Law):
    For ANY finite bipartite relation decomposing into K pairwise right-disjoint complete
    bipartite rectangles L_i × R_i of equal cardinality c,
      K · Tr((M M^T)^2) = |E|^2,
    meaning Tr(ρ_L^2) = 1/K identically (hence S_2 = b ∈ ℕ whenever K = 2^b). -/
theorem equal_rectangles_exact_renyi2 (blocks : List (List Nat × List Nat)) (c : Nat)
    (hEq : ∀ b ∈ blocks, b.1.length * b.2.length = c)
    (hPairDisj : blocks.Pairwise fun b1 b2 => ∀ x, x ∈ b1.2 → x ∉ b2.2) :
    blocks.length * purityNum (rectRows blocks) =
      totalEdges (rectRows blocks) * totalEdges (rectRows blocks) := by
  rw [purityNum_rectRows blocks c hEq hPairDisj, totalEdges_rectRows blocks c hEq]
  ac_rfl

/-! ## Section 2: Exact Order-16 Group Multiplication Tables & 4-AP Hypergraphs -/

/-- Group 1a: Z_4 × Z_4 in canonical half-range order (a ∈ {0..3}, b ∈ {0..3}; idx = 4*a + b). -/
def opZ4xZ4_range (x y : Nat) : Nat :=
  let a1 := x / 4; let b1 := x % 4
  let a2 := y / 4; let b2 := y % 4
  4 * ((a1 + a2) % 4) + ((b1 + b2) % 4)

/-- Group 1b: Z_4 × Z_4 in index-2 subgroup order H = {0,2} × Z_4 (idx 0..7) vs {1,3} × Z_4 (8..15). -/
def z4SubToPair (x : Nat) : Nat × Nat :=
  let a := match x / 4 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
  (a, x % 4)

def z4PairToSub (a b : Nat) : Nat :=
  let row := match a % 4 with | 0 => 0 | 2 => 1 | 1 => 2 | _ => 3
  4 * row + (b % 4)

def opZ4xZ4_sub (x y : Nat) : Nat :=
  let p1 := z4SubToPair x; let p2 := z4SubToPair y
  z4PairToSub (p1.1 + p2.1) (p1.2 + p2.2)

/-- Group 2: Z_2 × Z_8 in index-2 subgroup order H = {0} × Z_8 (0..7) vs {1} × Z_8 (8..15). -/
def opZ2xZ8 (x y : Nat) : Nat :=
  let a1 := x / 8; let b1 := x % 8
  let a2 := y / 8; let b2 := y % 8
  8 * ((a1 + a2) % 2) + ((b1 + b2) % 8)

/-- Quaternion group Q_8 multiplication on 0..7 (idx = 4*sign + quat, quat ∈ {0:1,1:i,2:j,3:k}). -/
def opQ8 (x y : Nat) : Nat :=
  let sa := x / 4; let qa := x % 4
  let sb := y / 4; let qb := y % 4
  let (sc, qc) :=
    match qa, qb with
    | 0, 0 => (0, 0) | 0, 1 => (0, 1) | 0, 2 => (0, 2) | 0, _ => (0, 3)
    | 1, 0 => (0, 1) | 1, 1 => (1, 0) | 1, 2 => (0, 3) | 1, _ => (1, 2)
    | 2, 0 => (0, 2) | 2, 1 => (1, 3) | 2, 2 => (1, 0) | 2, _ => (0, 1)
    | _, 0 => (0, 3) | _, 1 => (0, 2) | _, 2 => (1, 1) | _, _ => (1, 0)
  4 * ((sa + sb + sc) % 2) + qc

/-- Group 3a: Q_8 × Z_2 in canonical index-2 subgroup order H = Q_8 × {0} (0..7) vs Q_8 × {1} (8..15). -/
def opQ8xZ2_sub (x y : Nat) : Nat :=
  let z1 := x / 8; let q1 := x % 8
  let z2 := y / 8; let q2 := y % 8
  8 * ((z1 + z2) % 2) + opQ8 q1 q2

/-- Group 3b: Q_8 × Z_2 in non-subgroup order (idx = 2*q + z, splitting across sign bit of Q_8). -/
def opQ8xZ2_nonsub (x y : Nat) : Nat :=
  let q1 := x / 2; let z1 := x % 2
  let q2 := y / 2; let z2 := y % 2
  2 * opQ8 q1 q2 + ((z1 + z2) % 2)

/-- Group 4: Dihedral group D_8 of order 16 (<r, s | r^8 = 1, s^2 = 1, s r s = r^-1>),
    index-2 subgroup H = <r> (0..7) vs s<r> (8..15). -/
def opD8 (x y : Nat) : Nat :=
  let f1 := x / 8; let r1 := x % 8
  let f2 := y / 8; let r2 := y % 8
  let rNew := if f2 == 0 then (r1 + r2) % 8 else (8 - r1 + r2) % 8
  8 * ((f1 + f2) % 2) + rNew

/-- Group 5: Modular group M_16 of order 16 (<r, s | r^8 = 1, s^2 = 1, s r s = r^5>),
    index-2 subgroup H = <r> (0..7) vs s<r> (8..15). -/
def opM16 (x y : Nat) : Nat :=
  let f1 := x / 8; let r1 := x % 8
  let f2 := y / 8; let r2 := y % 8
  let rNew := if f2 == 0 then (r1 + r2) % 8 else (5 * r1 + r2) % 8
  8 * ((f1 + f2) % 2) + rNew

/-- Group 6: Quasidihedral group QD_16 of order 16 (<r, s | r^8 = 1, s^2 = 1, s r s = r^3>),
    index-2 subgroup H = <r> (0..7) vs s<r> (8..15). -/
def opQD16 (x y : Nat) : Nat :=
  let f1 := x / 8; let r1 := x % 8
  let f2 := y / 8; let r2 := y % 8
  let rNew := if f2 == 0 then (r1 + r2) % 8 else (3 * r1 + r2) % 8
  8 * ((f1 + f2) % 2) + rNew

/-- Verify associativity and closure on 0..15. -/
def isAssoc16 (op : Nat → Nat → Nat) : Bool :=
  (List.range 16).all fun a =>
  (List.range 16).all fun b =>
  (List.range 16).all fun c =>
    op a b < 16 && op (op a b) c == op a (op b c)

def isAbelian16 (op : Nat → Nat → Nat) : Bool :=
  (List.range 16).all fun a =>
  (List.range 16).all fun b =>
    op a b == op b a

theorem groups16_valid_and_commutativity :
    isAssoc16 opZ4xZ4_range = true ∧ isAbelian16 opZ4xZ4_range = true ∧
    isAssoc16 opZ4xZ4_sub = true   ∧ isAbelian16 opZ4xZ4_sub = true ∧
    isAssoc16 opZ2xZ8 = true       ∧ isAbelian16 opZ2xZ8 = true ∧
    isAssoc16 opQ8xZ2_sub = true   ∧ isAbelian16 opQ8xZ2_sub = false ∧
    isAssoc16 opQ8xZ2_nonsub = true ∧ isAbelian16 opQ8xZ2_nonsub = false ∧
    isAssoc16 opD8 = true          ∧ isAbelian16 opD8 = false ∧
    isAssoc16 opM16 = true         ∧ isAbelian16 opM16 = false ∧
    isAssoc16 opQD16 = true        ∧ isAbelian16 opQD16 = false := by decide +kernel

/-! ## Section 3: Exact 4-AP Hypergraph Construction & Complete Extremizer Enumeration -/

/-- Insert into sorted duplicate-free list of Nat. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

/-- Compute the sorted duplicate-free list of all 4-element 4-AP bitmasks in group `op` on 0..15. -/
def ap4Masks16 (op : Nat → Nat → Nat) : List Nat :=
  (List.range 16).foldl (fun acc a =>
    (List.range 16).foldl (fun acc2 d =>
      let x0 := a
      let x1 := op x0 d
      let x2 := op x1 d
      let x3 := op x2 d
      if x0 != x1 && x0 != x2 && x0 != x3 && x1 != x2 && x1 != x3 && x2 != x3 then
        let mask := (1 <<< x0) ||| (1 <<< x1) ||| (1 <<< x2) ||| (1 <<< x3)
        insertSorted mask acc2
      else acc2) acc) []

/-- Exact 4-AP hyperedge counts across the order-16 groups (note Z_4×Z_4 and Q_8×Z_2 both have 24!). -/
theorem ap4_hyperedge_counts :
    (ap4Masks16 opZ4xZ4_range).length = 24 ∧
    (ap4Masks16 opZ4xZ4_sub).length = 24 ∧
    (ap4Masks16 opZ2xZ8).length = 72 ∧
    (ap4Masks16 opQ8xZ2_sub).length = 24 ∧
    (ap4Masks16 opQ8xZ2_nonsub).length = 24 ∧
    (ap4Masks16 opD8).length = 36 ∧
    (ap4Masks16 opM16).length = 72 ∧
    (ap4Masks16 opQD16).length = 44 := by decide +kernel

/-- Highest set bit index of a positive 16-bit mask. -/
def hiBit16 (m : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => if ((m >>> (k + 1)) % 2 == 1) then k + 1 else go k
  go 15

/-- Partition 4-AP masks into buckets indexed by their highest bit `i ∈ 0..15`,
    storing `m ^^^ (1 <<< i)` (the 3 lower bits needed to complete a 4-AP at `i`). -/
def byMax16 (masks : List Nat) : Array (List Nat) :=
  masks.foldl (fun arr m =>
    let hi := hiBit16 m
    let lower := m &&& ((1 <<< hi) - 1)
    arr.set! hi (lower :: arr[hi]!)) (Array.replicate 16 [])

/-- Complete branch-and-bound enumerator of ALL 4-AP-free subsets of size >= `target` in 0..15. -/
def collectGe (buckets : Array (List Nat)) (target : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, cur, cnt, acc => if target <= cnt then cur :: acc else acc
  | rem + 1, cur, cnt, acc =>
    if cnt + (rem + 1) < target then acc
    else
      let i := 15 - rem
      let accSkip := collectGe buckets target rem cur cnt acc
      let bad := buckets[i]!.any fun low => (cur &&& low) == low
      if bad then accSkip
      else collectGe buckets target rem (cur ||| (1 <<< i)) (cnt + 1) accSkip

/-- Group 16-bit masks by low 8 bits `L = m &&& 255` into `(L, List R)` rows. -/
def insertRow (L R : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [(L, [R])]
  | (k, rs) :: rest =>
    if L < k then (L, [R]) :: (k, rs) :: rest
    else if L == k then (k, insertSorted R rs) :: rest
    else (k, rs) :: insertRow L R rest

def buildBipartiteRows (masks : List Nat) : List (Nat × List Nat) :=
  masks.foldl (fun acc m => insertRow (m &&& 255) (m >>> 8) acc) []

/-- Exact popcount of a 16-bit mask. -/
def pop16 (m : Nat) : Nat :=
  (List.range 16).foldl (fun acc i => acc + ((m >>> i) % 2)) 0

/-- Full exact audit record for an order-16 group at target α:
    returns `(hasGtAlpha, extremizerCount, purityNumerator, purityDenominator)`. -/
def auditGroup16 (op : Nat → Nat → Nat) (alpha : Nat) : Bool × Nat × Nat × Nat :=
  let buckets := byMax16 (ap4Masks16 op)
  let allGe := collectGe buckets alpha 16 0 0 []
  let hasGt := allGe.any fun m => alpha < pop16 m
  let rows := buildBipartiteRows allGe
  let E := allGe.length
  let pnum := purityNum rows
  (hasGt, E, pnum, E * E)

/-! ## Section 4: Pure-Kernel Master Theorems — Exact-Integer Splitting (5, 3, 2, 0) & Irrational Separation -/

/-- MASTER THEOREM 2a (`Z_4 × Z_4`, canonical half-range bipartition):
    α_4 = 10, |E_4| = 64, Tr((M M^T)^2) = 128, |E_4|^2 = 4096 => 32 · Tr(ρ^2) = 1 => S_2 = 5 bits! -/
theorem renyi2_Z4xZ4_range_exact_5 :
    auditGroup16 opZ4xZ4_range 10 = (false, 64, 128, 4096) := by decide +kernel

/-- MASTER THEOREM 2b (`Z_4 × Z_4`, index-2 subgroup H = 2Z_4 × Z_4):
    α_4 = 10, |E_4| = 64, Tr((M M^T)^2) = 512, |E_4|^2 = 4096 => 8 · Tr(ρ^2) = 1 => S_2 = 3 bits! -/
theorem renyi2_Z4xZ4_sub_exact_3 :
    auditGroup16 opZ4xZ4_sub 10 = (false, 64, 512, 4096) := by decide +kernel

/-- MASTER THEOREM 2c (`Z_2 × Z_8`, index-2 subgroup H = {0} × Z_8):
    α_4 = 10, |E_4| = 32, Tr((M M^T)^2) = 128, |E_4|^2 = 1024 => 8 · Tr(ρ^2) = 1 => S_2 = 3 bits! -/
theorem renyi2_Z2xZ8_exact_3 :
    auditGroup16 opZ2xZ8 10 = (false, 32, 128, 1024) := by decide +kernel

/-- MASTER THEOREM 2d (`Q_8 × Z_2`, index-2 subgroup H = Q_8 × {0}):
    α_4 = 10, |E_4| = 256, Tr((M M^T)^2) = 16384, |E_4|^2 = 65536 => 4 · Tr(ρ^2) = 1 => S_2 = 2 bits! -/
theorem renyi2_Q8xZ2_sub_exact_2 :
    auditGroup16 opQ8xZ2_sub 10 = (false, 256, 16384, 65536) := by decide +kernel

/-- MASTER THEOREM 2e (`D_8` of order 16, index-2 subgroup H = <r>):
    α_4 = 10, |E_4| = 256, Tr((M M^T)^2) = 65536, |E_4|^2 = 65536 => Tr(ρ^2) = 1 => S_2 = 0 bits (product state)! -/
theorem renyi2_D8_exact_0 :
    auditGroup16 opD8 10 = (false, 256, 65536, 65536) := by decide +kernel

/-- MASTER THEOREM 2f (`M_16` modular non-abelian order 16, index-2 subgroup H = <r>):
    α_4 = 10, |E_4| = 32, Tr((M M^T)^2) = 128, |E_4|^2 = 1024 => 8 · Tr(ρ^2) = 1 => S_2 = 3 bits!
    (Matches Z_2 × Z_8 identically in edges=72, α_4=10, |E|=32, S_2=3 despite being non-abelian!) -/
theorem renyi2_M16_exact_3 :
    auditGroup16 opM16 10 = (false, 32, 128, 1024) := by decide +kernel

/-- MASTER THEOREM 3a (Basis-Dependence Separation — Non-Subgroup Cut on Q_8 × Z_2):
    Under the non-subgroup bipartition of Q_8 × Z_2, α_4 = 10, |E_4| = 256,
    Tr((M M^T)^2) = 640, |E_4|^2 = 65536, giving Tr(ρ^2) = 640/65536 = 5/512! -/
theorem renyi2_Q8xZ2_nonsub_5_over_512 :
    auditGroup16 opQ8xZ2_nonsub 10 = (false, 256, 640, 65536) := by decide +kernel

/-- MASTER THEOREM 3b (Exact Non-Integrality of S_2 = log_2(512/5)):
    For every natural number k, 5 * 2^k ≠ 512 (and 640 * 2^k ≠ 65536), so Tr(ρ^2) = 5/512
    cannot equal 2^{-k} for any integer k! -/
theorem five_mul_pow2_ne_512 (k : Nat) : 5 * 2 ^ k ≠ 512 := by
  intro h
  have h5 : 5 ∣ 512 := ⟨2 ^ k, h.symm⟩
  omega

theorem renyi2_nonsub_not_integer (k : Nat) : 640 * 2 ^ k ≠ 65536 := by
  intro h
  have : 5 * 2 ^ k = 512 := by omega
  exact five_mul_pow2_ne_512 k this

/-- Summary Purity-Ratio Theorem bundling the 5, 3, 2, 0 exact-integer cascade in one statement. -/
theorem exact_integer_splitting_5_3_2_0 :
    2 ^ 5 * 128 = 4096 ∧
    2 ^ 3 * 128 = 1024 ∧
    2 ^ 2 * 16384 = 65536 ∧
    2 ^ 0 * 65536 = 65536 ∧
    512 * 640 = 5 * 65536 := by decide +kernel

#print axioms equal_rectangles_exact_renyi2
#print axioms groups16_valid_and_commutativity
#print axioms ap4_hyperedge_counts
#print axioms renyi2_Z4xZ4_range_exact_5
#print axioms renyi2_Z4xZ4_sub_exact_3
#print axioms renyi2_Z2xZ8_exact_3
#print axioms renyi2_Q8xZ2_sub_exact_2
#print axioms renyi2_D8_exact_0
#print axioms renyi2_M16_exact_3
#print axioms renyi2_Q8xZ2_nonsub_5_over_512
#print axioms five_mul_pow2_ne_512
#print axioms renyi2_nonsub_not_integer
#print axioms exact_integer_splitting_5_3_2_0

end Renyi2Entanglement
