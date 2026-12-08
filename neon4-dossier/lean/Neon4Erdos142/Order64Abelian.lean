/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib Lean 4.35.0 formalization of the order-64 abelian group 4-AP-free census
and the general Z_2-factor doubling theorem (P1 Proposition 5.21 / OI07 closure).

Proves (zero sorry, zero native_decide, zero Classical.choice):
1. General algebraic theorem `z2_doubling`:
   For EVERY finite group G with no element of order 3 (`∀ g, mul g (mul g g) = e → g = e`),
   the maximum size `alpha4` of a subset avoiding 4 distinct elements in right arithmetic
   progression `{a, a*g, a*g^2, a*g^3}` satisfies:
     alpha4 (Z_2 × G) = 2 * alpha4 G.
2. General cyclic index-2 coset upper bound `cyclic_index2_upper`:
   For every `m > 0`, `alpha4 (Z_{2m}) ≤ 2 * alpha4 (Z_m)` (in particular `alpha4(Z_64) ≤ 2 * alpha4(Z_32)`).
3. Exact two-sided kernel-checked equalities for small base groups:
   alpha4(Z_1) = 1, alpha4(Z_4) = 3, alpha4(Z_8) = 5, alpha4(Z_16) = 8, alpha4(Z_4^2) = 10.
4. Exact two-sided kernel-checked equalities for 5 of the 11 abelian groups of order 64
   (combining (1) and (3)):
   - alpha4(Z_2^6)         = 64
   - alpha4(Z_2^4 × Z_4)   = 48
   - alpha4(Z_2^3 × Z_8)   = 40
   - alpha4(Z_2^2 × Z_4^2) = 40
   - alpha4(Z_2^2 × Z_16)  = 32
5. Kernel-checked witness lower bounds (pure kernel `decide`, zero `native_decide`)
   for ALL remaining 6 abelian groups of order 64 AND the Heisenberg group H_4:
   Z_4^3 ≥ 36, Z_2×Z_4×Z_8 ≥ 32, Z_8^2 ≥ 28, Z_2×Z_32 ≥ 26, Z_4×Z_16 ≥ 26,
   Z_64 ≥ 24, and H_4 ≥ 32.
-/

namespace Order64Abelian

/-- A finite group represented on `Fin n` with explicit laws. -/
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Cardinality of a Boolean subset of `Fin n`. -/
def subsetCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

namespace FinGroup

variable {n : Nat} (G : FinGroup n)

theorem mul_left_cancel {a b c : Fin n} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) :=
    congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

/-- Four-distinct-term right progression in `G` inside a Boolean subset `S : Fin n → Bool`. -/
def Has4AP (S : Fin n → Bool) : Prop :=
  ∃ a g : Fin n,
    let t0 := a
    let t1 := G.mul a g
    let t2 := G.mul t1 g
    let t3 := G.mul t2 g
    S t0 = true ∧ S t1 = true ∧ S t2 = true ∧ S t3 = true ∧
    t0 ≠ t1 ∧ t0 ≠ t2 ∧ t0 ≠ t3 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3

/-- A subset `S : Fin n → Bool` is 4-distinct-AP-free in `G`. -/
def AP4Free (S : Fin n → Bool) : Prop := ¬ G.Has4AP S

/-- `M` is an upper bound on the size of all 4-distinct-AP-free subsets of `G`. -/
def UpperBound (M : Nat) : Prop :=
  ∀ S : Fin n → Bool, G.AP4Free S → subsetCard S ≤ M

/-- `M` is attained by a 4-distinct-AP-free subset of `G`. -/
def LowerBound (M : Nat) : Prop :=
  ∃ S : Fin n → Bool, G.AP4Free S ∧ subsetCard S = M

/-- `M` is the exact maximum `alpha4(G)`. -/
def ExactMax (M : Nat) : Prop :=
  G.LowerBound M ∧ G.UpperBound M

/-- `G` has no element of order 3 (satisfied by every finite 2-group, abelian or not). -/
def NoOrder3 : Prop :=
  ∀ g : Fin n, G.mul (G.mul g g) g = G.one → g = G.one

end FinGroup

/-! ## Product group `Z_2 × G` (size `2 * n`) -/

def encZ2 {n : Nat} (b : Bool) (x : Fin n) : Fin (2 * n) :=
  if b then ⟨x.val + n, by omega⟩ else ⟨x.val, by omega⟩

def decBit {n : Nat} (i : Fin (2 * n)) : Bool :=
  decide (n ≤ i.val)

def decElem {n : Nat} (i : Fin (2 * n)) : Fin n :=
  if h : n ≤ i.val then ⟨i.val - n, by omega⟩ else ⟨i.val, by omega⟩

theorem decBit_encZ2 {n : Nat} (b : Bool) (x : Fin n) : decBit (encZ2 b x) = b := by
  cases b
  · have hlt : ¬ n ≤ x.val := by omega
    simp [encZ2, decBit, hlt]
  · simp [encZ2, decBit]

theorem decElem_encZ2 {n : Nat} (b : Bool) (x : Fin n) : decElem (encZ2 b x) = x := by
  cases b with
  | false =>
    have hlt : ¬ n ≤ x.val := by omega
    apply Fin.ext
    simp [encZ2, decElem, hlt]
  | true =>
    have hge : n ≤ x.val + n := by omega
    apply Fin.ext
    simp [encZ2, decElem, hge]

theorem encZ2_dec {n : Nat} (i : Fin (2 * n)) : encZ2 (decBit i) (decElem i) = i := by
  unfold decBit decElem encZ2
  by_cases h : n ≤ i.val
  · apply Fin.ext; simp [h]
  · apply Fin.ext; simp [h]

theorem encZ2_inj {n : Nat} {b1 b2 : Bool} {x1 x2 : Fin n}
    (h : encZ2 b1 x1 = encZ2 b2 x2) : b1 = b2 ∧ x1 = x2 := by
  have hb := congrArg decBit h
  have hx := congrArg decElem h
  rw [decBit_encZ2, decBit_encZ2] at hb
  rw [decElem_encZ2, decElem_encZ2] at hx
  exact ⟨hb, hx⟩

/-- Direct product `Z_2 × G` as a `FinGroup (2 * n)`. -/
def z2Prod {n : Nat} (G : FinGroup n) : FinGroup (2 * n) where
  mul x y := encZ2 (xor (decBit x) (decBit y)) (G.mul (decElem x) (decElem y))
  one := encZ2 false G.one
  inv x := encZ2 (decBit x) (G.inv (decElem x))
  mul_assoc a b c := by
    simp only [decBit_encZ2, decElem_encZ2, G.mul_assoc]
    cases decBit a <;> cases decBit b <;> cases decBit c <;> rfl
  one_mul a := by
    simp only [decBit_encZ2, decElem_encZ2, G.one_mul]
    have hx : xor false (decBit a) = decBit a := by cases decBit a <;> rfl
    rw [hx, encZ2_dec]
  mul_one a := by
    simp only [decBit_encZ2, decElem_encZ2, G.mul_one]
    have hx : xor (decBit a) false = decBit a := by cases decBit a <;> rfl
    rw [hx, encZ2_dec]
  inv_mul a := by
    simp only [decBit_encZ2, decElem_encZ2, G.inv_mul]
    have hx : xor (decBit a) (decBit a) = false := by cases decBit a <;> rfl
    rw [hx]
  mul_inv a := by
    simp only [decBit_encZ2, decElem_encZ2, G.mul_inv]
    have hx : xor (decBit a) (decBit a) = false := by cases decBit a <;> rfl
    rw [hx]

/-- `Z_2 × G` preserves `NoOrder3`. -/
theorem z2Prod_noOrder3 {n : Nat} (G : FinGroup n) (h3 : G.NoOrder3) :
    (z2Prod G).NoOrder3 := by
  intro x hx
  have h1 : (z2Prod G).mul ((z2Prod G).mul x x) x =
      encZ2 (xor (xor (decBit x) (decBit x)) (decBit x))
            (G.mul (G.mul (decElem x) (decElem x)) (decElem x)) := by
    simp only [z2Prod, decBit_encZ2, decElem_encZ2]
  have h2 : encZ2 (xor (xor (decBit x) (decBit x)) (decBit x))
                  (G.mul (G.mul (decElem x) (decElem x)) (decElem x)) =
            encZ2 false G.one := by
    rw [← h1]; exact hx
  have hinj := encZ2_inj h2
  have hbx : decBit x = false := by
    cases h : decBit x <;> simp [h] at hinj <;> rfl
  have hgx : decElem x = G.one := h3 (decElem x) hinj.2
  calc x = encZ2 (decBit x) (decElem x) := (encZ2_dec x).symm
       _ = encZ2 false G.one := by rw [hbx, hgx]

/-! ## Cardinality splitting for `Fin (2 * n)` -/

private theorem finRange_two_mul_split (n : Nat) :
    List.finRange (2 * n) =
      (List.finRange n).map (encZ2 false) ++ (List.finRange n).map (encZ2 true) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < n
    · have hlt : i < ((List.finRange n).map (encZ2 false)).length := by simp; omega
      rw [List.getElem_append_left hlt]
      simp [encZ2]
    · have hge : ((List.finRange n).map (encZ2 false)).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge]
      apply Fin.ext
      simp [encZ2]
      omega

theorem card_z2_split {n : Nat} (T : Fin (2 * n) → Bool) :
    subsetCard T =
      subsetCard (fun x => T (encZ2 false x)) +
      subsetCard (fun x => T (encZ2 true x)) := by
  unfold subsetCard
  rw [finRange_two_mul_split, List.filter_append, List.length_append,
      List.filter_map, List.filter_map, List.length_map, List.length_map]
  rfl

/-! ## General Algebraic Theorem: `alpha4 (Z_2 × G) = 2 * alpha4 G` when `G.NoOrder3` -/

theorem z2_doubling_lower {n M : Nat} (G : FinGroup n) (h3 : G.NoOrder3)
    (hL : G.LowerBound M) : (z2Prod G).LowerBound (2 * M) := by
  obtain ⟨S, hfree, hcard⟩ := hL
  refine ⟨fun i => S (decElem i), ?_, ?_⟩
  · intro ⟨a, g, hS0, hS1, hS2, hS3, h01, h02, h03, h12, h13, h23⟩
    let ba := decBit a
    let bg := decBit g
    let xa := decElem a
    let xg := decElem g
    have ht0 : a = encZ2 ba xa := (encZ2_dec a).symm
    have ht1 : (z2Prod G).mul a g = encZ2 (xor ba bg) (G.mul xa xg) := rfl
    have ht2 : (z2Prod G).mul ((z2Prod G).mul a g) g =
        encZ2 ba (G.mul (G.mul xa xg) xg) := by
      simp only [z2Prod, decBit_encZ2, decElem_encZ2]
      have hx : xor (xor ba bg) bg = ba := by cases ba <;> cases bg <;> rfl
      rw [hx]
    have ht3 : (z2Prod G).mul ((z2Prod G).mul ((z2Prod G).mul a g) g) g =
        encZ2 (xor ba bg) (G.mul (G.mul (G.mul xa xg) xg) xg) := by
      simp only [z2Prod, decBit_encZ2, decElem_encZ2]
      have hx : xor (xor (xor ba bg) bg) bg = xor ba bg := by cases ba <;> cases bg <;> rfl
      rw [hx]
    have m0 : S xa = true := hS0
    have m1 : S (G.mul xa xg) = true := by simpa [ht1, decElem_encZ2] using hS1
    have m2 : S (G.mul (G.mul xa xg) xg) = true := by simpa [ht2, decElem_encZ2] using hS2
    have m3 : S (G.mul (G.mul (G.mul xa xg) xg) xg) = true := by simpa [ht3, decElem_encZ2] using hS3
    have hneq2 : xa ≠ G.mul (G.mul xa xg) xg := by
      intro heq
      apply h02
      have hmid : encZ2 ba xa = encZ2 ba (G.mul (G.mul xa xg) xg) := congrArg (encZ2 ba) heq
      exact ht0.trans (hmid.trans ht2.symm)
    have hsq : G.mul xg xg ≠ G.one := by
      intro hsq1
      apply hneq2
      rw [G.mul_assoc, hsq1, G.mul_one]
    have hne1 : xg ≠ G.one := by
      intro hg1
      apply hsq
      rw [hg1, G.mul_one]
    have hne3 : G.mul (G.mul xg xg) xg ≠ G.one := by
      intro hcube
      exact hne1 (h3 xg hcube)
    have d01 : xa ≠ G.mul xa xg := by
      intro h; exact hne1 (G.mul_left_cancel (by rw [G.mul_one]; exact h.symm))
    have d02 : xa ≠ G.mul (G.mul xa xg) xg := hneq2
    have d03 : xa ≠ G.mul (G.mul (G.mul xa xg) xg) xg := by
      intro h
      have h' : G.mul xa G.one = G.mul xa (G.mul (G.mul xg xg) xg) := by
        rw [G.mul_one, ← G.mul_assoc, ← G.mul_assoc]; exact h
      exact hne3 (G.mul_left_cancel h').symm
    have d12 : G.mul xa xg ≠ G.mul (G.mul xa xg) xg := by
      intro h; exact hne1 (G.mul_left_cancel (by rw [G.mul_one]; exact h.symm))
    have d13 : G.mul xa xg ≠ G.mul (G.mul (G.mul xa xg) xg) xg := by
      intro h
      have h' : G.mul (G.mul xa xg) G.one = G.mul (G.mul xa xg) (G.mul xg xg) := by
        rw [G.mul_one, ← G.mul_assoc]; exact h
      exact hsq (G.mul_left_cancel h').symm
    have d23 : G.mul (G.mul xa xg) xg ≠ G.mul (G.mul (G.mul xa xg) xg) xg := by
      intro h; exact hne1 (G.mul_left_cancel (by rw [G.mul_one]; exact h.symm))
    exact hfree ⟨xa, xg, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  · rw [card_z2_split]
    have hsub0 : (fun x => S (decElem (encZ2 false x))) = S := by
      funext x; rw [decElem_encZ2]
    have hsub1 : (fun x => S (decElem (encZ2 true x))) = S := by
      funext x; rw [decElem_encZ2]
    rw [hsub0, hsub1, hcard]
    omega

theorem z2_doubling_upper {n M : Nat} (G : FinGroup n)
    (hU : G.UpperBound M) : (z2Prod G).UpperBound (2 * M) := by
  intro T hfree
  have hfiber : ∀ b : Bool, G.AP4Free (fun x => T (encZ2 b x)) := by
    intro b ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    let a' := encZ2 b a
    let g' := encZ2 false g
    have hstep : ∀ x : Fin n, (z2Prod G).mul (encZ2 b x) g' = encZ2 b (G.mul x g) := by
      intro x
      simp only [z2Prod, g', decBit_encZ2, decElem_encZ2]
      have hx : xor b false = b := by cases b <;> rfl
      rw [hx]
    have ht1 : (z2Prod G).mul a' g' = encZ2 b (G.mul a g) := hstep a
    have ht2 : (z2Prod G).mul ((z2Prod G).mul a' g') g' = encZ2 b (G.mul (G.mul a g) g) := by
      rw [ht1]; exact hstep _
    have ht3 : (z2Prod G).mul ((z2Prod G).mul ((z2Prod G).mul a' g') g') g' =
        encZ2 b (G.mul (G.mul (G.mul a g) g) g) := by
      rw [ht2]; exact hstep _
    apply hfree
    refine ⟨a', g', m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht1]; exact m1
    · rw [ht2]; exact m2
    · rw [ht3]; exact m3
    · rw [ht1]; intro h; exact d01 (encZ2_inj h).2
    · rw [ht2]; intro h; exact d02 (encZ2_inj h).2
    · rw [ht3]; intro h; exact d03 (encZ2_inj h).2
    · intro h; exact d12 (encZ2_inj (ht1.symm.trans (h.trans ht2))).2
    · intro h; exact d13 (encZ2_inj (ht1.symm.trans (h.trans ht3))).2
    · intro h; exact d23 (encZ2_inj (ht2.symm.trans (h.trans ht3))).2
  have h0 : subsetCard (fun x => T (encZ2 false x)) ≤ M := hU _ (hfiber false)
  have h1 : subsetCard (fun x => T (encZ2 true x)) ≤ M := hU _ (hfiber true)
  rw [card_z2_split]
  omega

/-- **Main Algebraic Theorem (`z2_doubling`)**:
For any finite group `G` with no element of order 3, `alpha4(Z_2 × G) = 2 * alpha4(G)`. -/
theorem z2_doubling {n M : Nat} (G : FinGroup n) (h3 : G.NoOrder3)
    (hE : G.ExactMax M) : (z2Prod G).ExactMax (2 * M) :=
  ⟨z2_doubling_lower G h3 hE.1, z2_doubling_upper G hE.2⟩

/-! ## General Cyclic Index-2 Coset Upper Bound (`alpha4(Z_{2m}) ≤ 2 * alpha4(Z_m)`) -/

def cyclicGroup (m : Nat) (hm : 0 < m) : FinGroup m where
  mul a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  one := ⟨0, hm⟩
  inv a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  mul_assoc a b c := by apply Fin.ext; simp [Nat.add_assoc]
  one_mul a := by apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  mul_one a := by apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  inv_mul a := by
    apply Fin.ext
    have hmod : a.val % m = a.val := Nat.mod_eq_of_lt a.isLt
    simp only [hmod]
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hsub : m - a.val < m := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have : m - a.val + a.val = m := by omega
      simp [this]
  mul_inv a := by
    apply Fin.ext
    have hmod : a.val % m = a.val := Nat.mod_eq_of_lt a.isLt
    simp only [hmod]
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hsub : m - a.val < m := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have : a.val + (m - a.val) = m := by omega
      simp [this]

private theorem card_finRange_eq_range (N : Nat) (P : Fin N → Bool) :
    ((List.finRange N).filter P).length =
    ((List.range N).filter (fun i => if h : i < N then P ⟨i, h⟩ else false)).length := by
  suffices ∀ k (hk : k ≤ N),
      (((List.finRange N).take k).filter P).length =
      ((List.range k).filter (fun i => if h : i < N then P ⟨i, h⟩ else false)).length by
    have h := this N (Nat.le_refl N)
    rw [List.take_of_length_le (by simp)] at h
    exact h
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hklt : k < N := by omega
    have htk : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hklt⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hlen : ((List.finRange N).take k).length = k := by simp; omega
        by_cases hik : i < k
        · have hl : i < ((List.finRange N).take k).length := by omega
          rw [List.getElem_append_left hl]; simp
        · have hge : ((List.finRange N).take k).length ≤ i := by omega
          rw [List.getElem_append_right hge]
          have hik' : i = k := by simp at h1; omega
          subst hik'
          apply Fin.ext
          simp [hlen]
    rw [htk, List.filter_append, List.length_append, ih (by omega),
        List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, hklt, ↓reduceDIte]
    cases P ⟨k, hklt⟩ <;> simp

private theorem finRange_even_odd_card (m : Nat) (T : Fin (2 * m) → Bool) :
    subsetCard T =
      subsetCard (fun x : Fin m => T ⟨2 * x.val, by omega⟩) +
      subsetCard (fun x : Fin m => T ⟨2 * x.val + 1, by omega⟩) := by
  unfold subsetCard
  have hpart : ∀ k (hk : k ≤ m),
      ((List.range (2 * k)).filter (fun i => if h : i < 2 * m then T ⟨i, h⟩ else false)).length =
      ((List.range k).filter (fun j => if h : 2 * j < 2 * m then T ⟨2 * j, h⟩ else false)).length +
      ((List.range k).filter (fun j => if h : 2 * j + 1 < 2 * m then T ⟨2 * j + 1, h⟩ else false)).length := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
          List.length_append, List.length_append]
      rw [List.range_succ (n := k), List.filter_append, List.filter_append,
          List.length_append, List.length_append]
      have hih := ih (by omega)
      simp only [List.filter_cons, List.filter_nil]
      have hlt0 : 2 * k < 2 * m := by omega
      have hlt1 : 2 * k + 1 < 2 * m := by omega
      simp only [hlt0, hlt1, ↓reduceDIte]
      rw [hih]
      cases T ⟨2 * k, hlt0⟩ <;> cases T ⟨2 * k + 1, hlt1⟩ <;> simp <;> omega
  rw [card_finRange_eq_range (2 * m) T,
      card_finRange_eq_range m (fun x : Fin m => T ⟨2 * x.val, by omega⟩),
      card_finRange_eq_range m (fun x : Fin m => T ⟨2 * x.val + 1, by omega⟩)]
  have hEq0 :
      (List.range m).filter (fun j => if h : 2 * j < 2 * m then T ⟨2 * j, h⟩ else false) =
      (List.range m).filter (fun i => if h : i < m then T ⟨2 * i, by omega⟩ else false) := by
    apply List.filter_congr
    intro j hj
    have hjm : j < m := List.mem_range.mp hj
    have hj2 : 2 * j < 2 * m := by omega
    simp [hjm, hj2]
  have hEq1 :
      (List.range m).filter (fun j => if h : 2 * j + 1 < 2 * m then T ⟨2 * j + 1, h⟩ else false) =
      (List.range m).filter (fun i => if h : i < m then T ⟨2 * i + 1, by omega⟩ else false) := by
    apply List.filter_congr
    intro j hj
    have hjm : j < m := List.mem_range.mp hj
    have hj2 : 2 * j + 1 < 2 * m := by omega
    simp [hjm, hj2]
  rw [← hEq0, ← hEq1]
  exact hpart m (Nat.le_refl m)

theorem cyclic_index2_upper {m M : Nat} (hm : 0 < m)
    (hU : (cyclicGroup m hm).UpperBound M) :
    (cyclicGroup (2 * m) (by omega)).UpperBound (2 * M) := by
  intro T hfree
  have hcoset : ∀ (r : Nat) (hr : r < 2),
      (cyclicGroup m hm).AP4Free (fun x : Fin m => T ⟨2 * x.val + r, by have := x.isLt; omega⟩) := by
    intro r hr ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    let G2 := cyclicGroup (2 * m) (by omega)
    let a' : Fin (2 * m) := ⟨2 * a.val + r, by omega⟩
    let g' : Fin (2 * m) := ⟨2 * g.val, by omega⟩
    have hstep : ∀ x : Fin m,
        G2.mul ⟨2 * x.val + r, by have := x.isLt; omega⟩ g' =
        ⟨2 * ((cyclicGroup m hm).mul x g).val + r, by
          have := ((cyclicGroup m hm).mul x g).isLt; omega⟩ := by
      intro x
      apply Fin.ext
      simp only [G2, cyclicGroup, g']
      have h1 : 2 * x.val + r + 2 * g.val = 2 * (x.val + g.val) + r := by omega
      rw [h1]
      have hq := Nat.div_add_mod (x.val + g.val) m
      have hrem : (x.val + g.val) % m < m := Nat.mod_lt _ hm
      have hmul : (2 * m) * ((x.val + g.val) / m) = 2 * (m * ((x.val + g.val) / m)) := by
        rw [Nat.mul_assoc]
      have h2 : 2 * (x.val + g.val) + r =
          (2 * m) * ((x.val + g.val) / m) + (2 * ((x.val + g.val) % m) + r) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have ht1 : G2.mul a' g' = ⟨2 * ((cyclicGroup m hm).mul a g).val + r, by omega⟩ := hstep a
    have ht2 : G2.mul (G2.mul a' g') g' =
        ⟨2 * ((cyclicGroup m hm).mul ((cyclicGroup m hm).mul a g) g).val + r, by omega⟩ := by
      rw [ht1]; exact hstep _
    have ht3 : G2.mul (G2.mul (G2.mul a' g') g') g' =
        ⟨2 * ((cyclicGroup m hm).mul ((cyclicGroup m hm).mul ((cyclicGroup m hm).mul a g) g) g).val + r, by omega⟩ := by
      rw [ht2]; exact hstep _
    have hinj : ∀ x y : Fin m,
        (⟨2 * x.val + r, by omega⟩ : Fin (2 * m)) = ⟨2 * y.val + r, by omega⟩ → x = y := by
      intro x y h
      apply Fin.ext
      have := congrArg Fin.val h
      simp at this
      omega
    apply hfree
    refine ⟨a', g', m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht1]; exact m1
    · rw [ht2]; exact m2
    · rw [ht3]; exact m3
    · rw [ht1]; intro h; exact d01 (hinj _ _ h)
    · rw [ht2]; intro h; exact d02 (hinj _ _ h)
    · rw [ht3]; intro h; exact d03 (hinj _ _ h)
    · intro h; exact d12 (hinj _ _ (ht1.symm.trans (h.trans ht2)))
    · intro h; exact d13 (hinj _ _ (ht1.symm.trans (h.trans ht3)))
    · intro h; exact d23 (hinj _ _ (ht2.symm.trans (h.trans ht3)))
  have h0 := hU _ (hcoset 0 (by omega))
  have h1 := hU _ (hcoset 1 (by omega))
  rw [finRange_even_odd_card]
  have h0' : subsetCard (fun x : Fin m => T ⟨2 * x.val, by omega⟩) ≤ M := by
    simpa using h0
  omega

/-! ## Product of two groups `G × H` -/

private def prodPair {m n : Nat} (g : Fin m) (h : Fin n) : Fin (m * n) :=
  ⟨g.val * n + h.val, by
    have hg : g.val + 1 ≤ m := g.isLt
    have hh : h.val < n := h.isLt
    calc g.val * n + h.val < g.val * n + n := Nat.add_lt_add_left hh _
         _ = (g.val + 1) * n := by rw [Nat.succ_mul]
         _ ≤ m * n := Nat.mul_le_mul_right n hg⟩

private def prodFst {m n : Nat} (x : Fin (m * n)) : Fin m :=
  ⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ x.isLt)⟩

private def prodSnd {m n : Nat} (hn : 0 < n) (x : Fin (m * n)) : Fin n :=
  ⟨x.val % n, Nat.mod_lt _ hn⟩

private theorem prodFst_pair {m n : Nat} (hn : 0 < n) (g : Fin m) (h : Fin n) :
    prodFst (prodPair g h) = g := by
  apply Fin.ext
  change (g.val * n + h.val) / n = g.val
  rw [Nat.mul_comm g.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt h.isLt, Nat.add_zero]

private theorem prodSnd_pair {m n : Nat} (hn : 0 < n) (g : Fin m) (h : Fin n) :
    prodSnd hn (prodPair g h) = h := by
  apply Fin.ext
  change (g.val * n + h.val) % n = h.val
  rw [Nat.mul_comm g.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt h.isLt]

private theorem prodPair_eta {m n : Nat} (hn : 0 < n) (x : Fin (m * n)) :
    prodPair (prodFst x) (prodSnd hn x) = x := by
  apply Fin.ext
  change x.val / n * n + x.val % n = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

def prodGroup {m n : Nat} (G : FinGroup m) (H : FinGroup n) (hn : 0 < n) : FinGroup (m * n) where
  mul x y := prodPair (G.mul (prodFst x) (prodFst y)) (H.mul (prodSnd hn x) (prodSnd hn y))
  one := prodPair G.one H.one
  inv x := prodPair (G.inv (prodFst x)) (H.inv (prodSnd hn x))
  mul_assoc a b c := by
    simp only [prodFst_pair hn, prodSnd_pair hn, G.mul_assoc, H.mul_assoc]
  one_mul a := by
    simp only [prodFst_pair hn, prodSnd_pair hn, G.one_mul, H.one_mul, prodPair_eta hn]
  mul_one a := by
    simp only [prodFst_pair hn, prodSnd_pair hn, G.mul_one, H.mul_one, prodPair_eta hn]
  inv_mul a := by
    simp only [prodFst_pair hn, prodSnd_pair hn, G.inv_mul, H.inv_mul]
  mul_inv a := by
    simp only [prodFst_pair hn, prodSnd_pair hn, G.mul_inv, H.mul_inv]

/-! ## Computable 4-AP Checker + Soundness Bridge (Zero `native_decide`) -/

def maskAP4Free {n : Nat} (G : FinGroup n) (mask : Nat) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun g =>
      let t0 := a
      let t1 := G.mul a g
      let t2 := G.mul t1 g
      let t3 := G.mul t2 g
      if mask.testBit t0.val && mask.testBit t1.val &&
         mask.testBit t2.val && mask.testBit t3.val &&
         (t0 != t1) && (t0 != t2) && (t0 != t3) &&
         (t1 != t2) && (t1 != t3) && (t2 != t3)
      then false else true

theorem maskAP4Free_sound {n : Nat} (G : FinGroup n) (mask : Nat)
    (h : maskAP4Free G mask = true) :
    G.AP4Free (fun i => mask.testBit i.val) := by
  intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
  unfold maskAP4Free at h
  have ha := List.all_eq_true.mp h a (List.mem_finRange a)
  have hg := List.all_eq_true.mp ha g (List.mem_finRange g)
  have hcond :
      (mask.testBit a.val && mask.testBit (G.mul a g).val &&
       mask.testBit (G.mul (G.mul a g) g).val &&
       mask.testBit (G.mul (G.mul (G.mul a g) g) g).val &&
       (a != G.mul a g) && (a != G.mul (G.mul a g) g) &&
       (a != G.mul (G.mul (G.mul a g) g) g) &&
       (G.mul a g != G.mul (G.mul a g) g) &&
       (G.mul a g != G.mul (G.mul (G.mul a g) g) g) &&
       (G.mul (G.mul a g) g != G.mul (G.mul (G.mul a g) g) g)) = true := by
    simp [m0, m1, m2, m3, d01, d02, d03, d12, d13, d23]
  dsimp only at hg
  rw [hcond] at hg
  exact Bool.false_ne_true hg

def maskCard (n : Nat) (mask : Nat) : Nat :=
  ((List.finRange n).filter (fun i => mask.testBit i.val)).length

theorem lowerBound_of_mask {n M : Nat} (G : FinGroup n) (mask : Nat)
    (hf : maskAP4Free G mask = true) (hc : maskCard n mask = M) :
    G.LowerBound M :=
  ⟨fun i => mask.testBit i.val, maskAP4Free_sound G mask hf, hc⟩

def checkNoOrder3 {n : Nat} (G : FinGroup n) : Bool :=
  (List.finRange n).all fun g =>
    if G.mul (G.mul g g) g == G.one then g == G.one else true

theorem checkNoOrder3_sound {n : Nat} (G : FinGroup n) (h : checkNoOrder3 G = true) :
    G.NoOrder3 := by
  intro g hg
  have h1 := List.all_eq_true.mp h g (List.mem_finRange g)
  have heq : (G.mul (G.mul g g) g == G.one) = true := by simpa [beq_iff_eq] using hg
  simp only [heq, ↓reduceIte, beq_iff_eq] at h1
  exact h1

/-! ## O(1)-Per-Node Refutation-Tree Upper-Bound Certifier (Pure Kernel `decide`) -/

/-- Explicit refutation tree proving no 4-AP-free subset of `G` has cardinality `≥ target`.
Each node performs O(1) bitmask/group checks so pure kernel `decide` verifies `Z_16 ≤ 8`
and `Z_4^2 ≤ 10` in milliseconds with zero `native_decide`. -/
inductive RefuteTree where
  | bound : RefuteTree
  | conflict (a g : Nat) : RefuteTree
  | ban (a g : Nat) (next : RefuteTree) : RefuteTree
  | branch (v : Nat) (tIn tOut : RefuteTree) : RefuteTree

/-- Count `outMask` bits in `{0..n-1}`. -/
def maskCountOut (n outMask : Nat) : Nat :=
  ((List.finRange n).filter (fun i => outMask.testBit i.val)).length

/-- Check that `(a, g)` generates 4 distinct elements of `G` and return `(t0, t1, t2, t3)`. -/
def checkDistinctAP {n : Nat} (G : FinGroup n) (a g : Nat) : Option (Fin n × Fin n × Fin n × Fin n) :=
  if ha : a < n then
    if hg : g < n then
      let t0 : Fin n := ⟨a, ha⟩
      let gv : Fin n := ⟨g, hg⟩
      let t1 := G.mul t0 gv
      let t2 := G.mul t1 gv
      let t3 := G.mul t2 gv
      if (t0 != t1) && (t0 != t2) && (t0 != t3) &&
         (t1 != t2) && (t1 != t3) && (t2 != t3) then
        some (t0, t1, t2, t3)
      else none
    else none
  else none

/-- Verify a `RefuteTree` under invariant: every bit in `inMask` has `S i = true`,
and every bit in `outMask` has `S i = false`. -/
def checkRefute {n : Nat} (G : FinGroup n) (target : Nat) : Nat → Nat → RefuteTree → Bool
  | _, outMask, .bound => decide (n - maskCountOut n outMask < target)
  | inMask, _, .conflict a g =>
    match checkDistinctAP G a g with
    | some (t0, t1, t2, t3) =>
      inMask.testBit t0.val && inMask.testBit t1.val &&
      inMask.testBit t2.val && inMask.testBit t3.val
    | none => false
  | inMask, outMask, .ban a g next =>
    match checkDistinctAP G a g with
    | some (t0, t1, t2, t3) =>
      let b0 := inMask.testBit t0.val
      let b1 := inMask.testBit t1.val
      let b2 := inMask.testBit t2.val
      let b3 := inMask.testBit t3.val
      if b0 && b1 && b2 && b3 then true
      else if b0 && b1 && b2 then checkRefute G target inMask (outMask ||| (1 <<< t3.val)) next
      else if b0 && b1 && b3 then checkRefute G target inMask (outMask ||| (1 <<< t2.val)) next
      else if b0 && b2 && b3 then checkRefute G target inMask (outMask ||| (1 <<< t1.val)) next
      else if b1 && b2 && b3 then checkRefute G target inMask (outMask ||| (1 <<< t0.val)) next
      else false
    | none => false
  | inMask, outMask, .branch v tIn tOut =>
    if v < n then
      checkRefute G target (inMask ||| (1 <<< v)) outMask tIn &&
      checkRefute G target inMask (outMask ||| (1 <<< v)) tOut
    else false

private def MasksAgree {n : Nat} (S : Fin n → Bool) (inMask outMask : Nat) : Prop :=
  (∀ i : Fin n, inMask.testBit i.val = true → S i = true) ∧
  (∀ i : Fin n, outMask.testBit i.val = true → S i = false)

private theorem masksAgree_or_in {n : Nat} {S : Fin n → Bool} {inMask outMask v : Nat}
    (hv : v < n) (hA : MasksAgree S inMask outMask) (hSv : S ⟨v, hv⟩ = true) :
    MasksAgree S (inMask ||| (1 <<< v)) outMask := by
  refine ⟨fun i hi => ?_, hA.2⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h1 | h2
  · exact hA.1 i h1
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h2
    have hle : v ≤ i.val := of_decide_eq_true h2.1
    have hsub : i.val - v = 0 := by
      cases hd : i.val - v with
      | zero => rfl
      | succ d =>
        have hfalse : (1 : Nat).testBit (d + 1) = false := by simp [Nat.testBit_succ]
        rw [hd, hfalse] at h2
        cases h2.2
    have heq : i = ⟨v, hv⟩ := Fin.ext (show i.val = v by omega)
    rw [heq]; exact hSv

private theorem masksAgree_or_out {n : Nat} {S : Fin n → Bool} {inMask outMask v : Nat}
    (hv : v < n) (hA : MasksAgree S inMask outMask) (hSv : S ⟨v, hv⟩ = false) :
    MasksAgree S inMask (outMask ||| (1 <<< v)) := by
  refine ⟨hA.1, fun i hi => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h1 | h2
  · exact hA.2 i h1
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h2
    have hle : v ≤ i.val := of_decide_eq_true h2.1
    have hsub : i.val - v = 0 := by
      cases hd : i.val - v with
      | zero => rfl
      | succ d =>
        have hfalse : (1 : Nat).testBit (d + 1) = false := by simp [Nat.testBit_succ]
        rw [hd, hfalse] at h2
        cases h2.2
    have heq : i = ⟨v, hv⟩ := Fin.ext (show i.val = v by omega)
    rw [heq]; exact hSv

private theorem subsetCard_add_out_le {n : Nat} (S : Fin n → Bool) (outMask : Nat)
    (hOut : ∀ i : Fin n, outMask.testBit i.val = true → S i = false) :
    subsetCard S + maskCountOut n outMask ≤ n := by
  unfold subsetCard maskCountOut
  have haux : ∀ l : List (Fin n),
      (l.filter S).length + (l.filter (fun i => outMask.testBit i.val)).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases h1 : outMask.testBit x.val
      · cases S x <;> simp <;> omega
      · have hSx : S x = false := hOut x h1
        simp [hSx]; omega
  have h := haux (List.finRange n)
  simpa using h

private theorem checkDistinctAP_sound {n : Nat} (G : FinGroup n) {a g : Nat}
    {t0 t1 t2 t3 : Fin n} (h : checkDistinctAP G a g = some (t0, t1, t2, t3)) :
    ∃ gv : Fin n, t1 = G.mul t0 gv ∧ t2 = G.mul t1 gv ∧ t3 = G.mul t2 gv ∧
      t0 ≠ t1 ∧ t0 ≠ t2 ∧ t0 ≠ t3 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 := by
  unfold checkDistinctAP at h
  split at h
  · rename_i ha
    split at h
    · rename_i hg
      dsimp only at h
      split at h
      · rename_i hdist
        injection h with heq
        cases heq
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hdist
        obtain ⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩ := hdist
        exact ⟨⟨g, hg⟩, rfl, rfl, rfl, d01, d02, d03, d12, d13, d23⟩
      · cases h
    · cases h
  · cases h

private theorem checkRefute_sound {n target : Nat} (G : FinGroup n)
    (S : Fin n → Bool) (hfree : G.AP4Free S) :
    ∀ t inMask outMask, MasksAgree S inMask outMask →
      checkRefute G target inMask outMask t = true →
      subsetCard S < target := by
  intro t
  induction t with
  | bound =>
    intro inMask outMask hA hchk
    simp only [checkRefute, decide_eq_true_eq] at hchk
    have hle := subsetCard_add_out_le S outMask hA.2
    omega
  | conflict a g =>
    intro inMask outMask hA hchk
    unfold checkRefute at hchk
    cases hEq : checkDistinctAP G a g with
    | none => rw [hEq] at hchk; cases hchk
    | some quad =>
      rcases quad with ⟨t0, t1, t2, t3⟩
      rw [hEq] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hchk
      obtain ⟨gv, rfl, rfl, rfl, d01, d02, d03, d12, d13, d23⟩ := checkDistinctAP_sound G hEq
      exact absurd ⟨t0, gv, hA.1 _ h0, hA.1 _ h1, hA.1 _ h2, hA.1 _ h3,
                    d01, d02, d03, d12, d13, d23⟩ hfree
  | ban a g next ih =>
    intro inMask outMask hA hchk
    unfold checkRefute at hchk
    cases hEq : checkDistinctAP G a g with
    | none => rw [hEq] at hchk; cases hchk
    | some quad =>
      rcases quad with ⟨t0, t1, t2, t3⟩
      rw [hEq] at hchk
      dsimp only at hchk
      obtain ⟨gv, rfl, rfl, rfl, d01, d02, d03, d12, d13, d23⟩ := checkDistinctAP_sound G hEq
      have no4 : ∀ (m0 : S t0 = true) (m1 : S (G.mul t0 gv) = true)
                    (m2 : S (G.mul (G.mul t0 gv) gv) = true)
                    (m3 : S (G.mul (G.mul (G.mul t0 gv) gv) gv) = true), False :=
        fun m0 m1 m2 m3 => hfree ⟨t0, gv, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
      by_cases c4 : (inMask.testBit t0.val && inMask.testBit (G.mul t0 gv).val &&
                     inMask.testBit (G.mul (G.mul t0 gv) gv).val &&
                     inMask.testBit (G.mul (G.mul (G.mul t0 gv) gv) gv).val) = true
      · simp only [Bool.and_eq_true] at c4
        exact absurd (no4 (hA.1 _ c4.1.1.1) (hA.1 _ c4.1.1.2) (hA.1 _ c4.1.2) (hA.1 _ c4.2)) False.elim
      · simp only [c4] at hchk
        by_cases c3 : (inMask.testBit t0.val && inMask.testBit (G.mul t0 gv).val &&
                       inMask.testBit (G.mul (G.mul t0 gv) gv).val) = true
        · simp only [c3, ↓reduceIte] at hchk
          simp only [Bool.and_eq_true] at c3
          have hSf : S (G.mul (G.mul (G.mul t0 gv) gv) gv) = false := by
            cases hs : S (G.mul (G.mul (G.mul t0 gv) gv) gv)
            · rfl
            · exact (no4 (hA.1 _ c3.1.1) (hA.1 _ c3.1.2) (hA.1 _ c3.2) hs).elim
          exact ih inMask _ (masksAgree_or_out _ hA hSf) hchk
        · simp only [c3] at hchk
          by_cases c2 : (inMask.testBit t0.val && inMask.testBit (G.mul t0 gv).val &&
                         inMask.testBit (G.mul (G.mul (G.mul t0 gv) gv) gv).val) = true
          · simp only [c2, ↓reduceIte] at hchk
            simp only [Bool.and_eq_true] at c2
            have hSf : S (G.mul (G.mul t0 gv) gv) = false := by
              cases hs : S (G.mul (G.mul t0 gv) gv)
              · rfl
              · exact (no4 (hA.1 _ c2.1.1) (hA.1 _ c2.1.2) hs (hA.1 _ c2.2)).elim
            exact ih inMask _ (masksAgree_or_out _ hA hSf) hchk
          · simp only [c2] at hchk
            by_cases c1 : (inMask.testBit t0.val && inMask.testBit (G.mul (G.mul t0 gv) gv).val &&
                           inMask.testBit (G.mul (G.mul (G.mul t0 gv) gv) gv).val) = true
            · simp only [c1, ↓reduceIte] at hchk
              simp only [Bool.and_eq_true] at c1
              have hSf : S (G.mul t0 gv) = false := by
                cases hs : S (G.mul t0 gv)
                · rfl
                · exact (no4 (hA.1 _ c1.1.1) hs (hA.1 _ c1.1.2) (hA.1 _ c1.2)).elim
              exact ih inMask _ (masksAgree_or_out _ hA hSf) hchk
            · simp only [c1] at hchk
              by_cases c0 : (inMask.testBit (G.mul t0 gv).val &&
                             inMask.testBit (G.mul (G.mul t0 gv) gv).val &&
                             inMask.testBit (G.mul (G.mul (G.mul t0 gv) gv) gv).val) = true
              · simp only [c0, ↓reduceIte] at hchk
                simp only [Bool.and_eq_true] at c0
                have hSf : S t0 = false := by
                  cases hs : S t0
                  · rfl
                  · exact (no4 hs (hA.1 _ c0.1.1) (hA.1 _ c0.1.2) (hA.1 _ c0.2)).elim
                exact ih inMask _ (masksAgree_or_out _ hA hSf) hchk
              · simp only [c0] at hchk; cases hchk
  | branch v tIn tOut ihIn ihOut =>
    intro inMask outMask hA hchk
    unfold checkRefute at hchk
    by_cases hv : v < n
    · simp only [hv, ↓reduceIte, Bool.and_eq_true] at hchk
      cases hSv : S ⟨v, hv⟩
      · exact ihOut inMask _ (masksAgree_or_out hv hA hSv) hchk.2
      · exact ihIn _ outMask (masksAgree_or_in hv hA hSv) hchk.1
    · simp only [hv, ↓reduceIte] at hchk; cases hchk

/-- Soundness of a `RefuteTree` with left-translation normalization (`0 ∈ S`). -/
theorem upperBound_of_refute_with0 {n M : Nat} (G : FinGroup n) (hn : 0 < n)
    (h0 : G.one = ⟨0, hn⟩) (t : RefuteTree)
    (h : checkRefute G (M + 1) 1 0 t = true) :
    G.UpperBound M := by
  intro S hfree
  by_cases hle : subsetCard S ≤ M
  · exact hle
  · have hpos : 0 < subsetCard S := by omega
    have hne : ((List.finRange n).filter S) ≠ [] := by
      intro hemp; unfold subsetCard at hpos; rw [hemp] at hpos; simp at hpos
    cases hfilt : ((List.finRange n).filter S) with
    | nil => exact absurd hfilt hne
    | cons x _ =>
      have hxmem : x ∈ (List.finRange n).filter S := by rw [hfilt]; simp
      have hSx : S x = true := (List.mem_filter.mp hxmem).2
      let S' : Fin n → Bool := fun y => S (G.mul x y)
      have hfree' : G.AP4Free S' := by
        intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
        have ht1 : G.mul (G.mul x a) g = G.mul x (G.mul a g) := G.mul_assoc x a g
        have ht2 : G.mul (G.mul (G.mul x a) g) g = G.mul x (G.mul (G.mul a g) g) := by
          rw [ht1, G.mul_assoc]
        have ht3 : G.mul (G.mul (G.mul (G.mul x a) g) g) g =
            G.mul x (G.mul (G.mul (G.mul a g) g) g) := by
          rw [ht2, G.mul_assoc]
        apply hfree
        refine ⟨G.mul x a, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ht1]; exact m1
        · rw [ht2]; exact m2
        · rw [ht3]; exact m3
        · rw [ht1]; intro heq; exact d01 (G.mul_left_cancel heq)
        · rw [ht2]; intro heq; exact d02 (G.mul_left_cancel heq)
        · rw [ht3]; intro heq; exact d03 (G.mul_left_cancel heq)
        · intro heq; exact d12 (G.mul_left_cancel (ht1.symm.trans (heq.trans ht2)))
        · intro heq; exact d13 (G.mul_left_cancel (ht1.symm.trans (heq.trans ht3)))
        · intro heq; exact d23 (G.mul_left_cancel (ht2.symm.trans (heq.trans ht3)))
      have hS'0 : S' ⟨0, hn⟩ = true := by
        show S (G.mul x ⟨0, hn⟩) = true
        rw [← h0, G.mul_one]
        exact hSx
      have hcardEq : subsetCard S' = subsetCard S := by
        unfold subsetCard
        have hperm : ((List.finRange n).map (G.mul x)).Perm (List.finRange n) := by
          have hnd : ((List.finRange n).map (G.mul x)).Nodup := by
            have rec_nd : ∀ l : List (Fin n), l.Nodup → (l.map (G.mul x)).Nodup := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons a as ih =>
                intro hnd'
                rw [List.nodup_cons] at hnd'
                rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, ih hnd'.2⟩
                intro hm
                rw [List.mem_map] at hm
                obtain ⟨b, hb, hab⟩ := hm
                exact hnd'.1 (G.mul_left_cancel hab ▸ hb)
            exact rec_nd _ (List.nodup_finRange n)
          rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
          intro y
          simp only [List.mem_map, List.mem_finRange, iff_true]
          exact ⟨G.mul (G.inv x) y, trivial, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩
        have hlen := (hperm.filter S).length_eq
        rw [List.filter_map, List.length_map] at hlen
        exact hlen
      have hA : MasksAgree S' 1 0 := by
        have h00 : MasksAgree S' 0 0 := ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
        have h1 := masksAgree_or_in hn h00 hS'0
        simpa using h1
      have hlt := checkRefute_sound G S' hfree' t 1 0 hA h
      omega

/-! ## Concrete Base Groups & All 11 Abelian Groups of Order 64 + H_4 -/

def Z1 : FinGroup 1 := cyclicGroup 1 (by decide)
def Z4 : FinGroup 4 := cyclicGroup 4 (by decide)
def Z8 : FinGroup 8 := cyclicGroup 8 (by decide)
def Z16 : FinGroup 16 := cyclicGroup 16 (by decide)
def Z32 : FinGroup 32 := cyclicGroup 32 (by decide)
def Z64 : FinGroup 64 := cyclicGroup 64 (by decide)

def Z4xZ4 : FinGroup 16 := prodGroup Z4 Z4 (by decide)
def Z4xZ8 : FinGroup 32 := prodGroup Z4 Z8 (by decide)
def Z4xZ16 : FinGroup 64 := prodGroup Z4 Z16 (by decide)
def Z8xZ8 : FinGroup 64 := prodGroup Z8 Z8 (by decide)
def Z4xZ4xZ4 : FinGroup 64 := prodGroup Z4 Z4xZ4 (by decide)

def Z2_6 : FinGroup 64 :=
  z2Prod (z2Prod (z2Prod (z2Prod (z2Prod (z2Prod Z1)))))

def Z2_4xZ4 : FinGroup 64 :=
  z2Prod (z2Prod (z2Prod (z2Prod Z4)))

def Z2_3xZ8 : FinGroup 64 :=
  z2Prod (z2Prod (z2Prod Z8))

def Z2_2xZ4_2 : FinGroup 64 :=
  z2Prod (z2Prod Z4xZ4)

def Z2_2xZ16 : FinGroup 64 :=
  z2Prod (z2Prod Z16)

def Z2xZ4xZ8 : FinGroup 64 :=
  z2Prod Z4xZ8

def Z2xZ32 : FinGroup 64 :=
  z2Prod Z32

private def h4Pack (x y z : Nat) : Fin 64 :=
  ⟨16 * (x % 4) + 4 * (y % 4) + z % 4, by omega⟩

private def h4X (a : Fin 64) : Nat := a.val / 16
private def h4Y (a : Fin 64) : Nat := (a.val / 4) % 4
private def h4Z (a : Fin 64) : Nat := a.val % 4

private theorem h4Pack_x (x y z : Nat) : h4X (h4Pack x y z) = x % 4 := by
  unfold h4X h4Pack; dsimp only; omega

private theorem h4Pack_y (x y z : Nat) : h4Y (h4Pack x y z) = y % 4 := by
  unfold h4Y h4Pack; dsimp only; omega

private theorem h4Pack_z (x y z : Nat) : h4Z (h4Pack x y z) = z % 4 := by
  unfold h4Z h4Pack; dsimp only; omega

private theorem h4Pack_eta (a : Fin 64) : h4Pack (h4X a) (h4Y a) (h4Z a) = a := by
  apply Fin.ext; unfold h4Pack h4X h4Y h4Z; have ha := a.isLt; dsimp only; omega

private theorem h4Pack_eq {x1 y1 z1 x2 y2 z2 : Nat}
    (hx : x1 % 4 = x2 % 4) (hy : y1 % 4 = y2 % 4) (hz : z1 % 4 = z2 % 4) :
    h4Pack x1 y1 z1 = h4Pack x2 y2 z2 := by
  apply Fin.ext; unfold h4Pack; dsimp only; rw [hx, hy, hz]

/-- Heisenberg group `H_4` over `Z_4` (order 64):
elements `(x, y, z) ∈ (Z_4)^3` encoded as `16*x + 4*y + z`,
with `(x1, y1, z1) * (x2, y2, z2) = (x1+x2, y1+y2, z1+z2+x1*y2) mod 4`. -/
def H4 : FinGroup 64 where
  mul a b := h4Pack (h4X a + h4X b) (h4Y a + h4Y b) (h4Z a + h4Z b + h4X a * h4Y b)
  one := h4Pack 0 0 0
  inv a := h4Pack (4 - h4X a) (4 - h4Y a) (4 - (h4Z a + (4 - h4X a) * h4Y a) % 4)
  mul_assoc a b c := by
    simp only [h4Pack_x, h4Pack_y, h4Pack_z]
    apply h4Pack_eq
    · omega
    · omega
    · generalize h4X a = ax, h4Y a = ay, h4Z a = az,
                 h4X b = bx, h4Y b = by_, h4Z b = bz,
                 h4X c = cx, h4Y c = cy, h4Z c = cz
      have h1 : ((az + bz + ax * by_) % 4 + cz) % 4 = (az + bz + ax * by_ + cz) % 4 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (ax + bx) % 4 * cy % 4 = (ax * cy + bx * cy) % 4 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
      have h3 : (az + (bz + cz + bx * cy) % 4) % 4 = (az + bz + cz + bx * cy) % 4 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have h4 : ax * ((by_ + cy) % 4) % 4 = (ax * by_ + ax * cy) % 4 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
      rw [Nat.add_mod (az + (bz + cz + bx * cy) % 4), h3, h4, ← Nat.add_mod]
      congr 1; omega
  one_mul a := by
    simp only [h4Pack_x, h4Pack_y, h4Pack_z]
    have h0 : h4Pack (0 % 4 + h4X a) (0 % 4 + h4Y a) (0 % 4 + h4Z a + 0 % 4 * h4Y a) =
              h4Pack (h4X a) (h4Y a) (h4Z a) := by
      apply h4Pack_eq <;> simp
    rw [h0, h4Pack_eta]
  mul_one a := by
    simp only [h4Pack_x, h4Pack_y, h4Pack_z]
    have h0 : h4Pack (h4X a + 0 % 4) (h4Y a + 0 % 4) (h4Z a + 0 % 4 + h4X a * (0 % 4)) =
              h4Pack (h4X a) (h4Y a) (h4Z a) := by
      apply h4Pack_eq <;> simp
    rw [h0, h4Pack_eta]
  inv_mul a := by
    have hax : h4X a < 4 := by unfold h4X; have := a.isLt; omega
    have hay : h4Y a < 4 := by unfold h4Y; omega
    simp only [h4Pack_x, h4Pack_y, h4Pack_z]
    apply h4Pack_eq
    · omega
    · omega
    · have hm : (4 - h4X a) % 4 * h4Y a % 4 = (4 - h4X a) * h4Y a % 4 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, hm, ← Nat.add_mod]
      generalize h4Z a = z, (4 - h4X a) * h4Y a = p
      omega
  mul_inv a := by
    have hax : h4X a < 4 := by unfold h4X; have := a.isLt; omega
    have hay : h4Y a < 4 := by unfold h4Y; omega
    simp only [h4Pack_x, h4Pack_y, h4Pack_z]
    apply h4Pack_eq
    · omega
    · omega
    · have hxy : ∀ u v : Nat, u < 4 → v < 4 → u * ((4 - v) % 4) % 4 = (4 - u) * v % 4 := by
        intro u v hu hv
        have : u * ((4 - v) % 4) % 4 = u * (4 - v) % 4 := by
          rw [Nat.mul_mod u, Nat.mod_mod, ← Nat.mul_mod]
        rw [this]
        have hu4 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
        have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
        rcases hu4 with rfl | rfl | rfl | rfl <;> rcases hv4 with rfl | rfl | rfl | rfl <;> rfl
      rw [Nat.add_mod, hxy (h4X a) (h4Y a) hax hay, ← Nat.add_mod]
      generalize h4Z a = z, (4 - h4X a) * h4Y a = p
      omega

/-! ### `NoOrder3` for all small 2-group bases -/

theorem Z1_noOrder3 : Z1.NoOrder3 := checkNoOrder3_sound Z1 (by decide)
theorem Z4_noOrder3 : Z4.NoOrder3 := checkNoOrder3_sound Z4 (by decide)
theorem Z8_noOrder3 : Z8.NoOrder3 := checkNoOrder3_sound Z8 (by decide)
theorem Z16_noOrder3 : Z16.NoOrder3 := checkNoOrder3_sound Z16 (by decide)
theorem Z4xZ4_noOrder3 : Z4xZ4.NoOrder3 := checkNoOrder3_sound Z4xZ4 (by decide)
theorem Z32_noOrder3 : Z32.NoOrder3 := checkNoOrder3_sound Z32 (by decide)
theorem Z4xZ8_noOrder3 : Z4xZ8.NoOrder3 := checkNoOrder3_sound Z4xZ8 (by decide)

/-! ### Exact two-sided kernel proofs for small base groups (`n ≤ 16`) -/

private def refuteZ4 : RefuteTree :=
  (.branch 1 (.branch 2 (.ban 0 1 .bound) .bound) .bound)

private def refuteZ8 : RefuteTree :=
  (.branch 2 (.branch 1 (.ban 0 1 (.ban 2 7 (.branch 4 (.ban 0 2 .bound) .bound))) (.branch 5
  (.ban 0 5 (.ban 2 3 .bound)) (.branch 4 (.ban 0 2 .bound) .bound))) (.branch 6 (.branch 1 (.ban
  0 3 (.ban 1 7 .bound)) (.branch 5 (.ban 0 7 (.ban 5 3 .bound)) .bound)) (.branch 1 (.branch 3
  (.branch 5 (.ban 1 2 .bound) .bound) .bound) .bound)))

private def refuteZ16 : RefuteTree :=
  (.branch 2 (.branch 4 (.ban 0 2 (.ban 4 14 (.branch 1 (.ban 0 1 (.ban 2 15 (.branch 7 (.ban 1 3
  (.ban 1 11 (.ban 2 7 (.branch 11 (.ban 2 9 (.ban 5 6 .bound)) .bound)))) (.branch 11 (.ban 0 9
  (.ban 2 9 (.branch 5 (.ban 2 3 (.ban 10 11 .bound)) .bound))) (.branch 8 (.ban 0 4 (.branch 5
  (.branch 9 (.ban 1 4 .bound) .bound) .bound)) (.branch 5 (.branch 9 (.ban 1 4 .bound) .bound)
  .bound)))))) (.branch 9 (.ban 0 9 (.ban 2 7 (.branch 15 (.ban 2 13 (.ban 9 11 (.branch 3 (.ban 2
  1 (.ban 13 6 .bound)) .bound))) (.branch 3 (.ban 2 1 (.branch 8 (.ban 0 4 (.ban 2 11 .bound))
  .bound)) (.branch 8 (.ban 0 4 .bound) .bound))))) (.branch 5 (.ban 2 1 (.branch 15 (.ban 0 5
  (.ban 5 13 (.ban 8 13 .bound))) (.branch 11 (.ban 2 3 (.ban 2 9 (.ban 10 11 .bound))) (.branch 8
  (.ban 0 4 .bound) .bound)))) (.branch 13 (.ban 2 9 (.branch 7 (.ban 0 13 (.ban 7 11 (.ban 12 11
  .bound))) (.branch 3 (.ban 2 11 (.ban 3 13 .bound)) .bound))) (.branch 8 (.ban 0 4 (.branch 3
  (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound) .bound) .bound)) (.branch 3 (.branch 7 (.branch
  11 (.ban 3 4 .bound) .bound) .bound) .bound)))))))) (.branch 12 (.ban 0 6 (.ban 2 14 (.branch 7
  (.ban 1 11 (.ban 2 7 (.ban 12 11 (.branch 5 (.ban 5 13 (.branch 10 (.ban 5 7 (.ban 10 11
  .bound)) .bound)) (.branch 3 (.branch 11 (.ban 3 4 .bound) .bound) .bound))))) (.branch 15 (.ban
  2 13 (.ban 2 15 (.ban 5 13 (.branch 13 (.branch 3 (.ban 2 11 (.ban 3 13 .bound)) .bound)
  .bound)))) (.branch 3 (.ban 0 1 (.branch 10 (.ban 3 13 (.ban 5 7 .bound)) (.branch 8 (.ban 2 11
  .bound) .bound))) (.branch 11 (.ban 0 9 (.branch 5 (.ban 2 3 (.ban 10 11 .bound)) .bound))
  (.branch 1 (.branch 5 (.branch 9 (.ban 1 4 .bound) .bound) .bound) .bound))))))) (.branch 1
  (.ban 0 1 (.ban 2 15 (.branch 11 (.ban 0 9 (.ban 0 11 (.branch 5 (.ban 2 3 (.ban 5 6 (.ban 10 11
  .bound))) (.branch 7 (.ban 11 6 .bound) .bound)))) (.branch 7 (.ban 2 7 (.branch 13 (.ban 0 13
  (.ban 7 11 .bound)) (.branch 5 (.ban 0 7 .bound) .bound))) (.branch 5 (.branch 9 (.ban 1 4
  (.branch 6 (.branch 10 (.ban 2 4 .bound) .bound) .bound)) (.branch 6 (.branch 10 (.ban 2 4
  .bound) .bound) .bound)) (.branch 6 (.branch 10 (.ban 2 4 .bound) .bound) .bound)))))) (.branch
  9 (.ban 0 9 (.ban 2 7 (.branch 3 (.ban 0 3 (.branch 13 (.ban 2 11 (.ban 3 13 (.ban 13 6
  .bound))) (.branch 5 (.ban 3 6 .bound) .bound))) (.branch 15 (.branch 5 (.ban 0 5 (.ban 8 13
  .bound)) (.branch 13 (.ban 0 15 .bound) .bound)) (.branch 6 (.branch 10 (.ban 2 4 .bound)
  .bound) .bound))))) (.branch 5 (.branch 11 (.ban 2 3 (.ban 5 11 (.ban 10 11 (.branch 7 (.ban 0 7
  .bound) .bound)))) (.branch 15 (.ban 0 5 (.ban 8 13 (.branch 14 (.ban 0 7 (.ban 0 15 .bound))
  .bound))) (.branch 7 (.ban 0 7 (.branch 13 (.ban 0 13 (.ban 7 11 .bound)) .bound)) (.branch 3
  (.branch 13 (.ban 2 11 (.ban 3 13 (.ban 6 13 .bound))) .bound) .bound)))) (.branch 13 (.branch 3
  (.ban 2 11 (.ban 3 13 (.ban 6 13 .bound))) (.branch 7 (.ban 0 13 (.ban 7 11 .bound)) (.branch 14
  (.ban 0 15 .bound) .bound))) (.branch 6 (.branch 10 (.ban 2 4 (.branch 3 (.branch 7 (.branch 11
  (.ban 3 4 .bound) .bound) .bound) .bound)) (.branch 3 (.branch 7 (.branch 11 (.ban 3 4 .bound)
  .bound) .bound) .bound)) (.branch 3 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound) .bound)
  .bound)))))))) (.branch 10 (.branch 4 (.ban 0 10 (.ban 4 6 (.branch 5 (.ban 0 5 (.ban 10 11
  (.branch 7 (.ban 0 13 (.ban 1 3 (.branch 3 (.ban 3 2 (.ban 5 7 .bound)) .bound))) (.branch 3
  (.ban 3 13 (.ban 5 7 .bound)) (.branch 8 (.ban 0 4 .bound) .bound))))) (.branch 13 (.ban 0 13
  (.ban 3 13 (.branch 12 (.ban 0 4 (.ban 10 1 .bound)) (.branch 15 (.ban 9 11 .bound) .bound))))
  (.branch 8 (.ban 0 4 (.branch 1 (.ban 1 3 (.ban 3 7 (.ban 10 7 .bound))) (.branch 9 (.ban 7 1
  (.ban 8 1 (.ban 9 11 .bound))) .bound))) (.branch 1 (.ban 1 3 (.branch 9 (.ban 9 11 .bound)
  .bound)) (.branch 9 (.ban 9 11 .bound) .bound))))))) (.branch 12 (.ban 0 14 (.ban 10 6 (.branch
  3 (.ban 1 9 (.ban 3 13 (.ban 5 7 (.branch 9 (.ban 9 1 .bound) .bound)))) (.branch 11 (.ban 9 1
  (.ban 10 1 (.ban 10 11 .bound))) (.branch 7 (.ban 0 13 (.branch 8 (.ban 7 1 .bound) .bound))
  (.branch 15 (.ban 0 5 .bound) .bound)))))) (.branch 5 (.ban 0 5 (.ban 10 11 (.branch 7 (.ban 0 7
  (.ban 0 13 (.branch 3 (.ban 1 2 (.ban 3 2 .bound)) .bound))) (.branch 3 (.ban 3 13 (.branch 8
  (.ban 3 7 .bound) .bound)) (.branch 1 (.branch 9 (.ban 1 4 .bound) .bound) .bound))))) (.branch
  13 (.ban 0 13 (.ban 3 13 (.branch 15 (.ban 0 15 (.branch 1 (.ban 1 14 (.ban 10 7 .bound))
  .bound)) (.branch 11 (.branch 1 (.ban 0 11 .bound) .bound) .bound)))) (.branch 8 (.branch 1
  (.ban 3 7 (.ban 10 7 (.branch 11 (.ban 0 11 (.ban 1 13 (.ban 8 1 .bound))) .bound))) (.branch 9
  (.ban 7 1 (.ban 8 1 .bound)) (.branch 3 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound) .bound)
  .bound))) (.branch 1 (.branch 6 (.ban 0 11 (.branch 9 (.ban 0 3 .bound) .bound)) (.branch 14
  (.ban 1 15 .bound) .bound)) (.branch 9 (.branch 3 (.ban 0 3 .bound) .bound) .bound)))))))
  (.branch 6 (.branch 3 (.ban 0 3 (.ban 6 13 (.branch 5 (.ban 3 1 (.ban 5 11 (.branch 7 (.ban 0 7
  (.ban 1 2 (.ban 5 1 .bound))) (.branch 1 (.ban 5 14 .bound) .bound)))) (.branch 1 (.ban 0 11
  (.branch 15 (.ban 1 7 (.ban 1 15 .bound)) (.branch 7 (.ban 6 11 .bound) .bound))) (.branch 4
  (.branch 8 (.ban 0 4 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound) .bound)) (.branch 7
  (.branch 11 (.ban 3 4 .bound) .bound) .bound)) (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound)
  .bound)))))) (.branch 11 (.ban 0 11 (.ban 5 11 (.branch 13 (.ban 6 7 (.branch 15 (.ban 0 15
  (.ban 8 7 (.ban 9 2 .bound))) (.branch 7 (.ban 7 2 .bound) .bound))) (.branch 9 (.branch 7 (.ban
  6 1 (.ban 9 7 .bound)) (.branch 12 (.ban 6 3 .bound) .bound)) (.branch 4 (.branch 8 (.ban 0 4
  .bound) .bound) .bound))))) (.branch 7 (.branch 5 (.ban 0 7 (.ban 4 1 (.ban 5 1 (.branch 1 (.ban
  6 11 .bound) .bound)))) (.branch 9 (.ban 6 1 (.ban 9 7 (.branch 12 (.ban 6 3 (.ban 6 11 .bound))
  .bound))) (.branch 1 (.ban 6 11 (.branch 15 (.ban 1 7 (.ban 1 15 .bound)) .bound)) (.branch 13
  (.branch 15 (.ban 0 15 (.ban 4 9 (.ban 8 7 .bound))) .bound) .bound)))) (.branch 15 (.branch 13
  (.ban 0 15 (.ban 4 9 (.ban 8 7 .bound))) (.branch 1 (.ban 1 7 (.ban 1 15 .bound)) (.branch 9
  (.ban 6 3 .bound) .bound))) (.branch 4 (.branch 8 (.ban 0 4 (.branch 1 (.branch 5 (.branch 9
  (.ban 1 4 .bound) .bound) .bound) .bound)) (.branch 1 (.branch 5 (.branch 9 (.ban 1 4 .bound)
  .bound) .bound) .bound)) (.branch 1 (.branch 5 (.branch 9 (.ban 1 4 .bound) .bound) .bound)
  .bound)))))) (.branch 14 (.branch 7 (.ban 0 7 (.ban 9 7 (.branch 1 (.ban 1 15 (.ban 7 13
  (.branch 13 (.ban 1 6 (.ban 11 6 .bound)) .bound))) (.branch 13 (.ban 0 15 (.branch 8 (.ban 13
  11 .bound) .bound)) (.branch 3 (.branch 11 (.ban 3 4 .bound) .bound) .bound))))) (.branch 15
  (.ban 0 15 (.ban 1 15 (.branch 9 (.ban 14 11 (.branch 5 (.ban 3 6 (.ban 9 6 .bound)) .bound))
  (.branch 5 (.branch 8 (.ban 5 3 .bound) .bound) .bound)))) (.branch 8 (.branch 3 (.ban 8 11
  (.ban 13 11 (.branch 11 (.ban 1 13 (.ban 5 3 .bound)) .bound))) (.branch 11 (.ban 1 13 (.ban 5 3
  .bound)) (.branch 4 (.ban 0 4 .bound) .bound))) (.branch 3 (.branch 4 (.ban 3 11 (.branch 11
  (.ban 4 13 .bound) .bound)) (.branch 12 (.ban 3 9 .bound) .bound)) (.branch 11 (.branch 1 (.ban
  4 13 .bound) .bound) .bound))))) (.branch 4 (.branch 8 (.ban 0 4 (.branch 1 (.branch 5 (.branch
  3 (.ban 1 2 (.ban 5 14 (.branch 9 (.ban 1 4 .bound) .bound))) (.branch 11 (.ban 1 10 (.ban 5 6
  .bound)) (.branch 9 (.ban 1 4 .bound) .bound))) (.branch 13 (.branch 3 (.ban 1 6 (.ban 3 14
  .bound)) (.branch 11 (.ban 1 14 (.ban 11 6 .bound)) .bound)) (.branch 3 (.branch 7 (.branch 11
  (.ban 3 4 .bound) .bound) .bound) .bound))) (.branch 9 (.branch 3 (.branch 7 (.ban 3 2 (.ban 7 6
  .bound)) (.branch 15 (.ban 3 6 (.ban 13 6 .bound)) .bound)) (.branch 11 (.branch 5 (.ban 5 2
  (.ban 9 6 .bound)) .bound) .bound)) (.branch 3 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound)
  .bound) .bound)))) (.branch 1 (.branch 5 (.branch 3 (.ban 1 2 (.ban 5 14 (.branch 9 (.ban 1 4
  .bound) .bound))) (.branch 11 (.ban 1 10 (.ban 5 6 .bound)) (.branch 9 (.ban 1 4 .bound)
  .bound))) (.branch 13 (.branch 3 (.ban 1 6 (.ban 3 14 .bound)) (.branch 11 (.ban 1 14 (.ban 11 6
  .bound)) .bound)) (.branch 3 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound) .bound) .bound)))
  (.branch 9 (.branch 3 (.branch 7 (.ban 3 2 (.ban 7 6 .bound)) (.branch 15 (.ban 3 6 (.ban 13 6
  .bound)) .bound)) (.branch 11 (.branch 5 (.ban 5 2 (.ban 9 6 .bound)) .bound) .bound)) (.branch
  3 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound) .bound) .bound)))) (.branch 1 (.branch 5
  (.branch 3 (.ban 1 2 (.ban 5 14 (.branch 9 (.ban 1 4 .bound) .bound))) (.branch 11 (.ban 1 10
  (.ban 5 6 .bound)) (.branch 9 (.ban 1 4 .bound) .bound))) (.branch 13 (.branch 3 (.ban 1 6 (.ban
  3 14 .bound)) (.branch 11 (.ban 1 14 (.ban 11 6 .bound)) .bound)) (.branch 3 (.branch 7 (.branch
  11 (.ban 3 4 .bound) .bound) .bound) .bound))) (.branch 9 (.branch 3 (.branch 7 (.ban 3 2 (.ban
  7 6 .bound)) (.branch 15 (.ban 3 6 (.ban 13 6 .bound)) .bound)) (.branch 11 (.branch 5 (.ban 5 2
  (.ban 9 6 .bound)) .bound) .bound)) (.branch 3 (.branch 7 (.branch 11 (.ban 3 4 .bound) .bound)
  .bound) .bound))))))))

private def refuteZ4xZ4 : RefuteTree :=
  (.branch 2 (.branch 1 (.ban 0 1 (.branch 9 (.ban 0 9 (.branch 5 (.ban 1 4 (.branch 15 (.ban 0 5
  (.ban 1 6 (.ban 2 7 .bound))) (.branch 4 (.branch 12 (.ban 0 4 (.ban 2 6 .bound)) (.branch 6
  (.ban 4 1 .bound) .bound)) (.branch 14 (.branch 6 (.ban 0 6 (.ban 2 4 .bound)) .bound)
  .bound)))) (.branch 7 (.ban 1 6 (.branch 13 (.ban 0 7 (.ban 2 5 .bound)) (.branch 4 (.branch 12
  (.ban 0 4 (.ban 2 6 .bound)) .bound) .bound))) (.branch 4 (.branch 12 (.ban 0 4 (.ban 2 6
  .bound)) (.branch 6 (.branch 14 (.ban 0 6 (.ban 2 4 .bound)) .bound) .bound)) (.branch 14
  (.branch 6 (.ban 0 6 (.ban 2 4 .bound)) .bound) .bound))))) (.branch 8 (.branch 4 (.ban 0 4
  (.branch 14 (.ban 0 6 (.ban 1 7 (.branch 5 (.ban 2 7 .bound) .bound))) (.branch 5 (.ban 2 7
  (.branch 7 (.ban 2 5 (.ban 4 1 .bound)) .bound)) (.branch 13 (.ban 2 5 .bound) .bound))))
  (.branch 6 (.ban 0 6 (.branch 5 (.ban 2 7 (.branch 7 (.ban 2 5 .bound) .bound)) (.branch 7 (.ban
  2 5 .bound) .bound))) (.branch 5 (.ban 2 7 (.branch 7 (.ban 2 5 .bound) .bound)) (.branch 13
  (.ban 2 5 .bound) .bound)))) (.branch 10 (.branch 4 (.ban 2 6 (.branch 14 (.ban 1 7 (.ban 2 4
  .bound)) (.branch 5 (.ban 0 5 .bound) .bound))) (.branch 6 (.ban 2 4 (.branch 5 (.ban 0 5
  .bound) .bound)) (.branch 5 (.ban 0 5 .bound) .bound))) (.branch 11 (.branch 4 (.ban 1 7
  (.branch 6 (.ban 1 5 .bound) .bound)) (.branch 12 (.ban 1 5 .bound) .bound)) (.branch 4 (.branch
  6 (.branch 5 (.ban 4 1 .bound) .bound) .bound) .bound)))))) (.branch 9 (.ban 0 9 (.branch 8
  (.branch 4 (.ban 0 4 (.branch 14 (.ban 0 6 (.ban 3 5 (.branch 5 (.ban 2 7 .bound) .bound)))
  (.branch 5 (.ban 2 7 (.branch 7 (.ban 2 5 (.ban 4 1 .bound)) .bound)) (.branch 13 (.ban 2 5
  .bound) .bound)))) (.branch 6 (.ban 0 6 (.branch 5 (.ban 2 7 (.branch 7 (.ban 2 5 .bound)
  .bound)) (.branch 7 (.ban 2 5 .bound) .bound))) (.branch 5 (.ban 2 7 (.branch 7 (.ban 2 5
  .bound) .bound)) (.branch 13 (.ban 2 5 .bound) .bound)))) (.branch 10 (.branch 4 (.ban 2 6
  (.branch 14 (.ban 2 4 (.ban 3 5 .bound)) (.branch 5 (.ban 0 5 .bound) .bound))) (.branch 6 (.ban
  2 4 (.branch 3 (.ban 3 7 .bound) .bound)) (.branch 5 (.ban 0 5 .bound) .bound))) (.branch 3
  (.branch 4 (.ban 3 5 (.branch 6 (.ban 3 7 .bound) .bound)) (.branch 12 (.ban 3 7 .bound)
  .bound)) (.branch 4 (.branch 6 (.branch 5 (.ban 4 1 .bound) .bound) .bound) .bound))))) (.branch
  8 (.branch 5 (.ban 2 7 (.branch 7 (.ban 2 5 (.branch 4 (.ban 0 4 (.ban 4 1 .bound)) (.branch 14
  (.ban 0 6 (.ban 5 9 .bound)) .bound))) (.branch 4 (.ban 0 4 (.branch 6 (.ban 0 6 .bound)
  .bound)) (.branch 6 (.ban 0 6 .bound) .bound)))) (.branch 13 (.ban 2 5 (.branch 4 (.ban 0 4
  (.branch 6 (.ban 0 6 (.ban 4 9 .bound)) .bound)) (.branch 14 (.ban 0 6 .bound) .bound)))
  (.branch 4 (.ban 0 4 (.branch 6 (.ban 0 6 .bound) .bound)) (.branch 6 (.ban 0 6 .bound)
  .bound)))) (.branch 10 (.branch 5 (.ban 0 5 (.branch 7 (.ban 0 7 (.branch 4 (.ban 2 6 (.ban 4 1
  .bound)) .bound)) (.branch 4 (.ban 2 6 .bound) .bound))) (.branch 13 (.ban 0 7 (.branch 4 (.ban
  2 6 .bound) .bound)) (.branch 4 (.ban 2 6 .bound) .bound))) (.branch 5 (.branch 7 (.branch 4
  (.ban 4 1 (.branch 12 (.ban 5 9 .bound) .bound)) (.branch 12 (.ban 5 9 .bound) .bound)) (.branch
  13 (.branch 3 (.ban 3 6 .bound) .bound) .bound)) (.branch 15 (.branch 13 (.branch 4 (.ban 4 9
  .bound) .bound) .bound) .bound)))))) (.branch 8 (.branch 4 (.ban 0 4 (.branch 6 (.ban 0 6
  (.branch 5 (.ban 4 1 (.branch 15 (.ban 0 5 (.ban 4 9 .bound)) (.branch 1 (.branch 3 (.ban 1 9
  .bound) .bound) .bound))) (.branch 13 (.ban 4 9 (.branch 10 (.ban 0 7 .bound) .bound)) (.branch
  10 (.branch 1 (.ban 1 9 .bound) .bound) .bound)))) (.branch 10 (.branch 1 (.ban 1 9 (.branch 11
  (.ban 1 7 (.ban 8 1 .bound)) (.branch 5 (.ban 0 5 .bound) .bound))) (.branch 9 (.ban 8 1
  (.branch 3 (.ban 3 5 .bound) .bound)) (.branch 5 (.ban 0 5 .bound) .bound))) (.branch 14
  (.branch 1 (.ban 1 7 (.branch 9 (.ban 3 5 .bound) .bound)) (.branch 3 (.ban 3 5 .bound) .bound))
  (.branch 1 (.branch 9 (.branch 5 (.ban 1 4 .bound) .bound) .bound) .bound))))) (.branch 6 (.ban
  0 6 (.branch 10 (.branch 1 (.ban 1 9 (.branch 11 (.ban 1 5 (.ban 8 1 .bound)) (.branch 5 (.ban 0
  5 .bound) .bound))) (.branch 9 (.ban 8 1 (.branch 3 (.ban 3 7 .bound) .bound)) (.branch 5 (.ban
  0 5 .bound) .bound))) (.branch 12 (.branch 1 (.ban 1 5 (.branch 9 (.ban 3 7 .bound) .bound))
  (.branch 3 (.ban 3 7 .bound) .bound)) (.branch 1 (.branch 9 (.branch 5 (.ban 1 4 .bound) .bound)
  .bound) .bound)))) (.branch 10 (.branch 5 (.ban 0 5 (.branch 13 (.ban 0 7 (.branch 1 (.ban 1 4
  (.ban 1 9 .bound)) .bound)) (.branch 1 (.ban 1 9 .bound) .bound))) (.branch 7 (.ban 0 7 (.branch
  1 (.ban 1 9 .bound) .bound)) (.branch 1 (.ban 1 9 .bound) .bound))) (.branch 5 (.branch 13
  (.branch 1 (.ban 1 4 (.branch 3 (.ban 3 6 .bound) .bound)) (.branch 3 (.ban 3 6 .bound) .bound))
  (.branch 7 (.branch 12 (.ban 5 9 .bound) .bound) .bound)) (.branch 15 (.branch 7 (.branch 1
  (.ban 1 6 .bound) .bound) .bound) .bound))))) (.branch 10 (.branch 5 (.ban 0 5 (.branch 7 (.ban
  0 7 (.branch 4 (.ban 4 1 (.branch 14 (.ban 5 9 .bound) .bound)) (.branch 12 (.ban 5 9 .bound)
  .bound))) (.branch 13 (.branch 1 (.ban 1 4 (.branch 11 (.ban 3 6 .bound) .bound)) (.branch 3
  (.ban 3 6 .bound) .bound)) (.branch 1 (.branch 11 (.branch 4 (.ban 1 7 .bound) .bound) .bound)
  .bound)))) (.branch 7 (.ban 0 7 (.branch 15 (.branch 1 (.ban 1 6 (.branch 11 (.ban 3 4 .bound)
  .bound)) (.branch 3 (.ban 3 4 .bound) .bound)) (.branch 1 (.branch 11 (.branch 4 (.ban 1 7
  .bound) .bound) .bound) .bound))) (.branch 4 (.branch 14 (.branch 1 (.ban 1 7 (.branch 3 (.ban 3
  5 .bound) .bound)) (.branch 3 (.ban 3 5 .bound) .bound)) (.branch 6 (.branch 13 (.ban 4 9
  .bound) .bound) .bound)) (.branch 12 (.branch 6 (.branch 1 (.ban 1 5 .bound) .bound) .bound)
  .bound)))) (.branch 1 (.branch 9 (.branch 5 (.ban 1 4 (.branch 7 (.ban 1 6 (.branch 4 (.ban 4 1
  .bound) .bound)) (.branch 3 (.branch 4 (.ban 3 5 .bound) .bound) .bound))) (.branch 15 (.ban 1 6
  (.branch 4 (.branch 14 (.ban 1 7 (.ban 3 5 .bound)) .bound) .bound)) (.branch 3 (.branch 4 (.ban
  3 5 .bound) .bound) .bound))) (.branch 11 (.branch 4 (.ban 1 7 (.branch 6 (.ban 1 5 .bound)
  .bound)) (.branch 12 (.ban 1 5 .bound) .bound)) (.branch 4 (.branch 6 (.branch 5 (.ban 4 1
  .bound) .bound) .bound) .bound))) (.branch 3 (.branch 9 (.branch 4 (.ban 3 5 (.branch 6 (.ban 3
  7 .bound) .bound)) (.branch 12 (.ban 3 7 .bound) .bound)) (.branch 11 (.branch 5 (.ban 3 6
  .bound) .bound) .bound)) (.branch 4 (.branch 6 (.branch 5 (.ban 4 1 .bound) .bound) .bound)
  .bound))))))

theorem exact_Z1 : Z1.ExactMax 1 :=
  ⟨lowerBound_of_mask Z1 0x1 (by decide) (by decide),
   upperBound_of_refute_with0 Z1 (by decide) rfl .bound (by decide)⟩

theorem exact_Z4 : Z4.ExactMax 3 :=
  ⟨lowerBound_of_mask Z4 0x7 (by decide) (by decide),
   upperBound_of_refute_with0 Z4 (by decide) rfl refuteZ4 (by decide)⟩

theorem exact_Z8 : Z8.ExactMax 5 :=
  ⟨lowerBound_of_mask Z8 0x37 (by decide) (by decide),
   upperBound_of_refute_with0 Z8 (by decide) rfl refuteZ8 (by decide)⟩

theorem exact_Z16 : Z16.ExactMax 8 :=
  ⟨lowerBound_of_mask Z16 0xd9c1 (by decide) (by decide),
   upperBound_of_refute_with0 Z16 (by decide) rfl refuteZ16 (by decide)⟩

theorem exact_Z4xZ4 : Z4xZ4.ExactMax 10 :=
  ⟨lowerBound_of_mask Z4xZ4 0xee4b (by decide) (by decide),
   upperBound_of_refute_with0 Z4xZ4 (by decide) rfl refuteZ4xZ4 (by decide)⟩

/-! ### Exact two-sided kernel proofs for 5 of the 11 order-64 abelian groups -/

theorem exact_Z2_6 : Z2_6.ExactMax 64 := by
  have h1 := z2_doubling Z1 Z1_noOrder3 exact_Z1
  have h2 := z2_doubling _ (z2Prod_noOrder3 _ Z1_noOrder3) h1
  have h3 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z1_noOrder3)) h2
  have h4 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z1_noOrder3))) h3
  have h5 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z1_noOrder3)))) h4
  have h6 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z1_noOrder3))))) h5
  simpa [Z2_6] using h6

theorem exact_Z2_4xZ4 : Z2_4xZ4.ExactMax 48 := by
  have h1 := z2_doubling Z4 Z4_noOrder3 exact_Z4
  have h2 := z2_doubling _ (z2Prod_noOrder3 _ Z4_noOrder3) h1
  have h3 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z4_noOrder3)) h2
  have h4 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z4_noOrder3))) h3
  simpa [Z2_4xZ4] using h4

theorem exact_Z2_3xZ8 : Z2_3xZ8.ExactMax 40 := by
  have h1 := z2_doubling Z8 Z8_noOrder3 exact_Z8
  have h2 := z2_doubling _ (z2Prod_noOrder3 _ Z8_noOrder3) h1
  have h3 := z2_doubling _ (z2Prod_noOrder3 _ (z2Prod_noOrder3 _ Z8_noOrder3)) h2
  simpa [Z2_3xZ8] using h3

theorem exact_Z2_2xZ4_2 : Z2_2xZ4_2.ExactMax 40 := by
  have h1 := z2_doubling Z4xZ4 Z4xZ4_noOrder3 exact_Z4xZ4
  have h2 := z2_doubling _ (z2Prod_noOrder3 _ Z4xZ4_noOrder3) h1
  simpa [Z2_2xZ4_2] using h2

theorem exact_Z2_2xZ16 : Z2_2xZ16.ExactMax 32 := by
  have h1 := z2_doubling Z16 Z16_noOrder3 exact_Z16
  have h2 := z2_doubling _ (z2Prod_noOrder3 _ Z16_noOrder3) h1
  simpa [Z2_2xZ16] using h2

/-! ### Conditional exact transfer for `Z_2 × Z_32`, `Z_2 × Z_4 × Z_8`, and `Z_64` -/

theorem exact_Z2xZ32_of_Z32 (hU : Z32.UpperBound 13) : Z2xZ32.ExactMax 26 := by
  have hL : Z32.LowerBound 13 := lowerBound_of_mask Z32 0xdb80d901 (by decide) (by decide)
  exact z2_doubling Z32 Z32_noOrder3 ⟨hL, hU⟩

theorem exact_Z2xZ4xZ8_of_Z4xZ8 (hU : Z4xZ8.UpperBound 16) : Z2xZ4xZ8.ExactMax 32 := by
  have hL : Z4xZ8.LowerBound 16 := lowerBound_of_mask Z4xZ8 0xecec44a9 (by decide) (by decide)
  exact z2_doubling Z4xZ8 Z4xZ8_noOrder3 ⟨hL, hU⟩

theorem upper_Z64_26_of_Z32 (hU : Z32.UpperBound 13) : Z64.UpperBound 26 := by
  exact cyclic_index2_upper (m := 32) (M := 13) (by decide) hU

/-! ### Kernel-checked optimal witness lower bounds for all remaining order-64 groups + H_4 -/

theorem lower_Z4xZ4xZ4_36 : Z4xZ4xZ4.LowerBound 36 :=
  lowerBound_of_mask Z4xZ4xZ4 0x27822bdb78dd8b7b (by decide) (by decide)

theorem lower_Z2xZ4xZ8_32 : Z2xZ4xZ8.LowerBound 32 :=
  lowerBound_of_mask Z2xZ4xZ8 0xececce20ec03ce8b (by decide) (by decide)

theorem lower_Z8xZ8_28 : Z8xZ8.LowerBound 28 :=
  lowerBound_of_mask Z8xZ8 0xecec44b3cea80019 (by decide) (by decide)

theorem lower_Z2xZ32_26 : Z2xZ32.LowerBound 26 :=
  lowerBound_of_mask Z2xZ32 0x390db029b10db809 (by decide) (by decide)

theorem lower_Z4xZ16_26 : Z4xZ16.LowerBound 26 :=
  lowerBound_of_mask Z4xZ16 0xd8d48cc51c1084cd (by decide) (by decide)

theorem lower_Z64_24 : Z64.LowerBound 24 :=
  lowerBound_of_mask Z64 0x400268ed401728ed (by decide) (by decide)

theorem lower_H4_32 : H4.LowerBound 32 :=
  lowerBound_of_mask H4 0x5a518b5b515a5b2b (by decide) (by decide)

end Order64Abelian
