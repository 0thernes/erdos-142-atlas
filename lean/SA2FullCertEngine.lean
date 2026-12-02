import SheraliAdamsUniversal

/-!
# Sound Zero-Mathlib Kernel Rational Dual-Certificate Verifier for Full Round-2 Sherali-Adams (`T5.13`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`Classical.choice`
Lean 4.35.0 kernel verifier for exact integer-weighted rational dual certificates of the full
Round-2 Sherali-Adams LP `SA2FullFeasible N D y1 y2 y3` (repaired from Erratum `E34`, matching
`GrokU.UFull` and `verify_sa_round2_certs.py` verbatim).

## Key Architecture
- Every degree-`≤ 3` monomial on `[0, N)` (`N ≤ 30`) is encoded as a unique 15-bit key `< 32768`:
  - `key1 a = 1 + a` (`a < 31`)
  - `key2 a b = 32 + 32 * a + b` (`a < b < 31`)
  - `key3 a b c = 1024 + 1024 * a + 32 * b + c` (`a < b < c < 31`)
- A fixed-depth `15`-level binary integer trie `ITree` accumulates arbitrary dual combinations
  in `O(15)` reductions per monomial with a 10-line algebraic linearity proof (`ITree.eval_add`).
- Soundness theorem `sa2Full_upper_of_cert`: if `verifySA2Cert N denom rhsNum slackNum terms = true`,
  then for EVERY `D > 0` and EVERY `SA2FullFeasible N D y1 y2 y3`:
  `denom * sumY1 N y1 ≤ (rhsNum + slackNum) * D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SA2FullCertEngine

open SA2DualSoundness SheraliAdamsUniversal

/-! ## 1. Exact `[0, D]` Moment Bounds for `SA2FullFeasible` -/

theorem y2_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    0 ≤ y2 i j ∧ y2 i j ≤ (D : Int) := by
  have h111 := h.atom111 i j j hi hj hj
  have h110 := h.atom110 i j j hi hj hj
  have h100 := h.atom100 i j j hi hj hj
  have h000 := h.atom000 i j j hi hj hj
  have hd : y3 i j j = y2 i j := by
    rw [h.y3_symm12 i j j hi hj hj, h.y3_symm23 j i j hj hi hj, h.y3_diag12 j i hj hi,
      h.y2_symm j i hj hi]
  have hhi := h.hi1 i hi
  have hlo := h.lo1 i hi
  rw [hd] at h111 h110 h100 h000
  have h110' := h.atom110 i i j hi hi hj
  have hd2 : y3 i i j = y2 i j := h.y3_diag12 i j hi hj
  have hdi : y2 i i = y1 i := h.y2_diag i hi
  rw [hd2, hdi] at h110'
  omega

theorem y3_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    0 ≤ y3 i j k ∧ y3 i j k ≤ (D : Int) := by
  have h111 := h.atom111 i j k hi hj hk
  have h110 := h.atom110 i j k hi hj hk
  have h2 := y2_bounds h hi hj
  omega

/-! ## 2. 15-Bit Monomial Keying & Binary Integer Trie (`ITree`) -/

def key1 (a : Nat) : Nat := 1 + a
def key2 (a b : Nat) : Nat := 32 + 32 * a + b
def key3 (a b c : Nat) : Nat := 1024 + 1024 * a + 32 * b + c

/-- Canonical sorted monomial key (strictly `< 32768` for indices `< 31`). -/
def keySort2 (a b : Nat) : Nat :=
  if a == b then key1 a
  else if a < b then key2 a b
  else key2 b a

def keySort3 (a b c : Nat) : Nat :=
  if a == b then keySort2 a c
  else if a == c then keySort2 a b
  else if b == c then keySort2 a b
  else if a < b then
    if b < c then key3 a b c
    else if a < c then key3 a c b
    else key3 c a b
  else
    if a < c then key3 b a c
    else if b < c then key3 b c a
    else key3 c b a

/-- Evaluate a monomial key against `(y1, y2, y3)`. -/
def evalKey (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int) (k : Nat) : Int :=
  if k == 0 then 0
  else if k < 32 then y1 (k - 1)
  else if k < 1024 then
    let q := k - 32
    y2 (q / 32) (q % 32)
  else
    let q := k - 1024
    y3 (q / 1024) ((q / 32) % 32) (q % 32)

/-- Decidable check whether a key represents a genuine 3-AP inside `[0, N)`. -/
def keyIs3AP (N k : Nat) : Bool :=
  if k < 1024 then false
  else
    let q := k - 1024
    let a := q / 1024
    let b := (q / 32) % 32
    let c := q % 32
    decide (a < b ∧ b < c ∧ c < N ∧ b - a = c - b)

/-- Decidable check that a nonzero key decodes to valid strictly increasing indices `< N`. -/
def keyValid (N k : Nat) : Bool :=
  if k == 0 then false
  else if k < 32 then decide (k - 1 < N)
  else if k < 1024 then
    let q := k - 32
    let a := q / 32
    let b := q % 32
    decide (a < b ∧ b < N)
  else
    let q := k - 1024
    let a := q / 1024
    let b := (q / 32) % 32
    let c := q % 32
    decide (a < b ∧ b < c ∧ c < N)

theorem evalKey_key1 {a : Nat} (ha : a < 31) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) :
    evalKey y1 y2 y3 (key1 a) = y1 a := by
  unfold evalKey key1
  have h1 : (1 + a == 0) = false := beq_false_of_ne (by omega)
  have h2 : 1 + a < 32 := by omega
  simp [h1, h2]

theorem evalKey_key2 {a b : Nat} (ha : a < 31) (hb : b < 31) (y1 : Nat → Int)
    (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int) :
    evalKey y1 y2 y3 (key2 a b) = y2 a b := by
  unfold evalKey key2
  have h1 : (32 + 32 * a + b == 0) = false := beq_false_of_ne (by omega)
  have h2 : ¬ (32 + 32 * a + b < 32) := by omega
  have h3 : 32 + 32 * a + b < 1024 := by omega
  have hq : 32 + 32 * a + b - 32 = 32 * a + b := by omega
  have hd : (32 * a + b) / 32 = a := by omega
  have hm : (32 * a + b) % 32 = b := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, hq, hd, hm]

theorem evalKey_key3 {a b c : Nat} (ha : a < 31) (hb : b < 31) (hc : c < 31)
    (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int) :
    evalKey y1 y2 y3 (key3 a b c) = y3 a b c := by
  unfold evalKey key3
  have h1 : (1024 + 1024 * a + 32 * b + c == 0) = false := beq_false_of_ne (by omega)
  have h2 : ¬ (1024 + 1024 * a + 32 * b + c < 32) := by omega
  have h3 : ¬ (1024 + 1024 * a + 32 * b + c < 1024) := by omega
  have hq : 1024 + 1024 * a + 32 * b + c - 1024 = 1024 * a + 32 * b + c := by omega
  have hd1 : (1024 * a + 32 * b + c) / 1024 = a := by omega
  have hd2 : ((1024 * a + 32 * b + c) / 32) % 32 = b := by omega
  have hm : (1024 * a + 32 * b + c) % 32 = c := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, hq, hd1, hd2, hm]

theorem evalKey_keySort2 {N D a b : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    (hN : N ≤ 31) (ha : a < N) (hb : b < N) :
    evalKey y1 y2 y3 (keySort2 a b) = y2 a b := by
  unfold keySort2
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalKey_key1 (by omega), h.y2_diag a ha]
  · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]; exact evalKey_key2 (by omega) (by omega) y1 y2 y3
    · simp only [hlt, ↓reduceIte]
      rw [evalKey_key2 (by omega) (by omega), h.y2_symm b a hb ha]

theorem evalKey_keySort3 {N D a b c : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    (hN : N ≤ 31) (ha : a < N) (hb : b < N) (hc : c < N) :
    evalKey y1 y2 y3 (keySort3 a b c) = y3 a b c := by
  have sym12 : ∀ x y z, x < N → y < N → z < N → y3 x y z = y3 y x z := h.y3_symm12
  have sym23 : ∀ x y z, x < N → y < N → z < N → y3 x y z = y3 x z y := h.y3_symm23
  have sym13 : ∀ x y z, x < N → y < N → z < N → y3 x y z = y3 z y x := fun x y z hx hy hz => by
    rw [sym12 x y z hx hy hz, sym23 y x z hy hx hz, sym12 y z x hy hz hx]
  unfold keySort3
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalKey_keySort2 h hN ha hc, h.y3_diag12 a c ha hc]
  · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
    by_cases hac : a = c
    · subst hac
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalKey_keySort2 h hN ha hb, sym23 a b a ha hb ha, h.y3_diag12 a b ha hb]
    · simp only [beq_false_of_ne hac, Bool.false_eq_true, ↓reduceIte]
      by_cases hbc : b = c
      · subst hbc
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [evalKey_keySort2 h hN ha hb, sym13 a b b ha hb hb, h.y3_diag12 b a hb ha, h.y2_symm b a hb ha]
      · simp only [beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : a < b
        · simp only [h1, ↓reduceIte]
          by_cases h2 : b < c
          · simp only [h2, ↓reduceIte]; exact evalKey_key3 (by omega) (by omega) (by omega) y1 y2 y3
          · simp only [h2, ↓reduceIte]
            by_cases h3 : a < c
            · simp only [h3, ↓reduceIte]
              rw [evalKey_key3 (by omega) (by omega) (by omega), sym23 a c b ha hc hb]
            · simp only [h3, ↓reduceIte]
              rw [evalKey_key3 (by omega) (by omega) (by omega), sym12 c a b hc ha hb, sym23 a c b ha hc hb]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : a < c
          · simp only [h2, ↓reduceIte]
            rw [evalKey_key3 (by omega) (by omega) (by omega), sym12 b a c hb ha hc]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : b < c
            · simp only [h3, ↓reduceIte]
              rw [evalKey_key3 (by omega) (by omega) (by omega), sym23 b c a hb hc ha, sym12 b a c hb ha hc]
            · simp only [h3, ↓reduceIte]
              rw [evalKey_key3 (by omega) (by omega) (by omega), sym13 c b a hc hb ha]

theorem evalKey_zero_of_is3AP {N D k : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    (hap : keyIs3AP N k = true) :
    evalKey y1 y2 y3 k = 0 := by
  unfold keyIs3AP at hap
  split at hap
  · cases hap
  · rename_i hge
    simp only [decide_eq_true_eq] at hap
    rcases hap with ⟨hab, hbc, hcN, hdiff⟩
    unfold evalKey
    have h0 : (k == 0) = false := beq_false_of_ne (by omega)
    have h32 : ¬ (k < 32) := by omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, h32, hge]
    let q := k - 1024
    let a := q / 1024
    let b := (q / 32) % 32
    let c := q % 32
    let d := b - a
    have hd : 0 < d := by dsimp only [d, b, a, q]; omega
    have hb_eq : b = a + d := by dsimp only [d, b, a, q]; omega
    have hc_eq : c = a + 2 * d := by dsimp only [d, c, b, a, q]; omega
    change y3 a b c = 0
    rw [hb_eq, hc_eq]
    exact h.ap_zero a d hd (by dsimp only [d, c, b, a, q]; omega)

theorem evalKey_bounds_of_valid {N D k : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    (hval : keyValid N k = true) :
    0 ≤ evalKey y1 y2 y3 k ∧ evalKey y1 y2 y3 k ≤ (D : Int) := by
  unfold keyValid at hval
  unfold evalKey
  by_cases h0 : (k == 0) = true
  · simp [h0] at hval
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hval ⊢
    by_cases h32 : k < 32
    · simp only [h32, ↓reduceIte, decide_eq_true_eq] at hval ⊢
      exact ⟨h.lo1 (k - 1) hval, h.hi1 (k - 1) hval⟩
    · simp only [h32, ↓reduceIte] at hval ⊢
      by_cases h1024 : k < 1024
      · simp only [h1024, ↓reduceIte, decide_eq_true_eq] at hval ⊢
        exact y2_bounds h (by omega) (by omega)
      · simp only [h1024, ↓reduceIte, decide_eq_true_eq] at hval ⊢
        exact y3_bounds h (by omega) (by omega) (by omega)

/-- Fixed-depth LSB-first binary trie storing `Int` coefficients keyed by `Nat < 2^d`. -/
inductive ITree where
  | empty : ITree
  | leaf (v : Int) : ITree
  | node (l r : ITree) : ITree

/-- Add `delta` at key `k` inside an `ITree` of depth `d`. -/
def ITree.add : Nat → Nat → Int → ITree → ITree
  | 0, _, delta, .empty => .leaf delta
  | 0, _, delta, .leaf v => .leaf (v + delta)
  | 0, _, delta, .node _ _ => .leaf delta
  | d + 1, k, delta, t =>
    let (l, r) := match t with
      | .node l r => (l, r)
      | _ => (.empty, .empty)
    if k % 2 == 0 then .node (ITree.add d (k / 2) delta l) r
    else .node l (ITree.add d (k / 2) delta r)

/-- Exact weighted sum `∑_k coeff(k) * val(k)` of an `ITree` of depth `d`. -/
def ITree.eval (val : Nat → Int) : Nat → ITree → Int
  | _, .empty => 0
  | 0, .leaf v => v * val 0
  | _ + 1, .leaf _ => 0
  | 0, .node _ _ => 0
  | d + 1, .node l r =>
    ITree.eval (fun j => val (2 * j)) d l + ITree.eval (fun j => val (2 * j + 1)) d r

/-- Well-formedness: leaves appear only at depth `0` and nodes only at depth `> 0`. -/
def ITree.WF : Nat → ITree → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => ITree.WF d l ∧ ITree.WF d r

theorem ITree.wf_empty (d : Nat) : ITree.WF d .empty := by
  cases d <;> trivial

theorem ITree.wf_add (d k : Nat) (delta : Int) (t : ITree) (hwf : ITree.WF d t) :
    ITree.WF d (ITree.add d k delta t) := by
  induction d generalizing k t with
  | zero => cases t <;> trivial
  | succ d ih =>
    cases t with
    | empty =>
      simp only [ITree.add]
      split
      · exact ⟨ih (k / 2) .empty (wf_empty d), wf_empty d⟩
      · exact ⟨wf_empty d, ih (k / 2) .empty (wf_empty d)⟩
    | leaf _ => exact False.elim hwf
    | node l r =>
      simp only [ITree.add]
      split
      · exact ⟨ih (k / 2) l hwf.1, hwf.2⟩
      · exact ⟨hwf.1, ih (k / 2) r hwf.2⟩

theorem ITree.eval_add (d : Nat) : ∀ (val : Nat → Int) (k : Nat) (delta : Int) (t : ITree),
    ITree.WF d t → k < 2 ^ d →
    ITree.eval val d (ITree.add d k delta t) = ITree.eval val d t + delta * val k := by
  induction d with
  | zero =>
    intro val k delta t hwf hk
    have hk0 : k = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hk0
    cases t with
    | empty => simp [ITree.add, ITree.eval]
    | leaf v => simp [ITree.add, ITree.eval, Int.add_mul]
    | node _ _ => exact False.elim hwf
  | succ d ih =>
    intro val k delta t hwf hk
    have hk2 : k / 2 < 2 ^ d := by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      omega
    cases t with
    | empty =>
      simp only [ITree.add]
      by_cases heven : (k % 2 == 0) = true
      · simp only [heven, ↓reduceIte, ITree.eval]
        rw [ih (fun j => val (2 * j)) (k / 2) delta .empty (wf_empty d) hk2]
        have hkeq : 2 * (k / 2) = k := by
          have : k % 2 = 0 := beq_iff_eq.mp heven
          omega
        simp [ITree.eval, hkeq]
      · simp only [heven, Bool.false_eq_true, ↓reduceIte, ITree.eval]
        rw [ih (fun j => val (2 * j + 1)) (k / 2) delta .empty (wf_empty d) hk2]
        have hkeq : 2 * (k / 2) + 1 = k := by
          have hne : k % 2 ≠ 0 := fun h => heven (beq_iff_eq.mpr h)
          omega
        simp [ITree.eval, hkeq]
    | leaf _ => exact False.elim hwf
    | node l r =>
      simp only [ITree.add]
      by_cases heven : (k % 2 == 0) = true
      · simp only [heven, ↓reduceIte, ITree.eval]
        rw [ih (fun j => val (2 * j)) (k / 2) delta l hwf.1 hk2]
        have hkeq : 2 * (k / 2) = k := by
          have : k % 2 = 0 := beq_iff_eq.mp heven
          omega
        rw [hkeq]; omega
      · simp only [heven, Bool.false_eq_true, ↓reduceIte, ITree.eval]
        rw [ih (fun j => val (2 * j + 1)) (k / 2) delta r hwf.2 hk2]
        have hkeq : 2 * (k / 2) + 1 = k := by
          have hne : k % 2 ≠ 0 := fun h => heven (beq_iff_eq.mpr h)
          omega
        rw [hkeq]; omega

/-- Traverse an `ITree` to compute total positive residual slack `(ok, slack)` over `[0, D]`:
    For every leaf `(key, v)` with `v ≠ 0`:
    - If `keyIs3AP N key`: `val key = 0`, so `v * val key = 0` (slack `0`).
    - Else requires `keyValid N key = true` (so `0 ≤ val key ≤ D`):
      if `v > 0`, adds `v` to slack (`v * val key ≤ v * D`);
      if `v ≤ 0`, adds `0` (`v * val key ≤ 0`). -/
def ITree.slackCheck (N : Nat) : Nat → Nat → Nat → ITree → Option Int
  | _, _, _, .empty => some 0
  | 0, key, _, .leaf v =>
    if v == 0 then some 0
    else if keyIs3AP N key then some 0
    else if keyValid N key then some (if v > 0 then v else 0)
    else none
  | _ + 1, _, _, .leaf _ => none
  | 0, _, _, .node _ _ => none
  | d + 1, prefixKey, bitVal, .node l r =>
    match ITree.slackCheck N d prefixKey (2 * bitVal) l,
          ITree.slackCheck N d (prefixKey + bitVal) (2 * bitVal) r with
    | some sl, some sr => some (sl + sr)
    | _, _ => none

theorem ITree.slackCheck_sound {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3) :
    ∀ (d : Nat) (prefixKey bitVal : Nat) (t : ITree) (sl : Int),
      ITree.slackCheck N d prefixKey bitVal t = some sl →
      ITree.eval (fun j => evalKey y1 y2 y3 (prefixKey + bitVal * j)) d t ≤ sl * (D : Int) := by
  intro d
  induction d with
  | zero =>
    intro prefixKey bitVal t sl hchk
    cases t with
    | empty =>
      simp only [ITree.slackCheck, Option.some.injEq] at hchk
      subst hchk; simp [ITree.eval]
    | node _ _ => simp [ITree.slackCheck] at hchk
    | leaf v =>
      simp only [ITree.eval, Nat.mul_zero, Nat.add_zero]
      simp only [ITree.slackCheck] at hchk
      by_cases hv0 : (v == 0) = true
      · simp only [hv0, ↓reduceIte, Option.some.injEq] at hchk
        have hveq : v = 0 := beq_iff_eq.mp hv0
        subst hveq; subst hchk; simp
      · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hap : keyIs3AP N prefixKey = true
        · simp only [hap, ↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          rw [evalKey_zero_of_is3AP h hap]; simp
        · simp only [hap, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hval : keyValid N prefixKey = true
          · simp only [hval, ↓reduceIte, Option.some.injEq] at hchk
            subst hchk
            have hb := evalKey_bounds_of_valid h hval
            by_cases hpos : v > 0
            · simp only [hpos, ↓reduceIte]
              exact Int.mul_le_mul_of_nonneg_left hb.2 (by omega)
            · simp only [hpos, ↓reduceIte, Int.zero_mul]
              have hle0 : v ≤ 0 := by omega
              exact Int.mul_nonpos_of_nonpos_of_nonneg hle0 hb.1
          · simp [hval] at hchk
  | succ d ih =>
    intro prefixKey bitVal t sl hchk
    cases t with
    | empty =>
      simp only [ITree.slackCheck, Option.some.injEq] at hchk
      subst hchk; simp [ITree.eval]
    | leaf _ => simp [ITree.slackCheck] at hchk
    | node l r =>
      simp only [ITree.slackCheck] at hchk
      cases hl : ITree.slackCheck N d prefixKey (2 * bitVal) l with
      | none => rw [hl] at hchk; simp at hchk
      | some s1 =>
        cases hr : ITree.slackCheck N d (prefixKey + bitVal) (2 * bitVal) r with
        | none => rw [hl, hr] at hchk; simp at hchk
        | some s2 =>
          rw [hl, hr] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          simp only [ITree.eval]
          have ih1 := ih prefixKey (2 * bitVal) l s1 hl
          have ih2 := ih (prefixKey + bitVal) (2 * bitVal) r s2 hr
          have e1 : (fun j => evalKey y1 y2 y3 (prefixKey + bitVal * (2 * j))) =
              (fun j => evalKey y1 y2 y3 (prefixKey + 2 * bitVal * j)) := by
            funext j; congr 1
            have hmul : bitVal * (2 * j) = 2 * bitVal * j := by
              rw [← Nat.mul_assoc, Nat.mul_comm bitVal 2]
            omega
          have e2 : (fun j => evalKey y1 y2 y3 (prefixKey + bitVal * (2 * j + 1))) =
              (fun j => evalKey y1 y2 y3 (prefixKey + bitVal + 2 * bitVal * j)) := by
            funext j; congr 1
            have hmul : bitVal * (2 * j + 1) = bitVal + 2 * bitVal * j := by
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm bitVal 2, Nat.add_comm]
            omega
          rw [e1, e2, Int.add_mul]
          omega

/-! ## 3. Dual Term Syntax, Accumulation & Exact Soundness Theorem -/

/-- Compact dual term matching `verify_sa_round2_certs.py` tags:
    - `atom w a b c mask` (`0 ≤ mask < 8`)
    - `ap0 w a d` (`a, a+d, a+2d`)
    - `ap2 w a d u v fkind` (`fkind ∈ {0:11, 1:10, 2:01, 3:00}`) -/
inductive DualTerm where
  | atom (w : Nat) (a b c mask : Nat) : DualTerm
  | ap0  (w : Nat) (a d : Nat) : DualTerm
  | ap2  (w : Nat) (a d u v fkind : Nat) : DualTerm

/-- Add `c * y_S` (using canonical sorted keys) into the `15`-bit residual trie. -/
def addK1 (a : Nat) (c : Int) (t : ITree) : ITree := ITree.add 15 (key1 a) c t
def addK2 (a b : Nat) (c : Int) (t : ITree) : ITree := ITree.add 15 (keySort2 a b) c t
def addK3 (a b c : Nat) (v : Int) (t : ITree) : ITree := ITree.add 15 (keySort3 a b c) v t

theorem key1_lt {a : Nat} (ha : a < 31) : key1 a < 2 ^ 15 := by unfold key1; omega
theorem key2_lt {a b : Nat} (ha : a < 31) (hb : b < 31) : key2 a b < 2 ^ 15 := by unfold key2; omega
theorem key3_lt {a b c : Nat} (ha : a < 31) (hb : b < 31) (hc : c < 31) : key3 a b c < 2 ^ 15 := by
  unfold key3; omega

theorem keySort2_lt {a b : Nat} (ha : a < 31) (hb : b < 31) : keySort2 a b < 2 ^ 15 := by
  unfold keySort2
  split
  · exact key1_lt ha
  · split
    · exact key2_lt ha hb
    · exact key2_lt hb ha

theorem keySort3_lt {a b c : Nat} (ha : a < 31) (hb : b < 31) (hc : c < 31) :
    keySort3 a b c < 2 ^ 15 := by
  unfold keySort3
  split
  · exact keySort2_lt ha hc
  · split
    · exact keySort2_lt ha hb
    · split
      · exact keySort2_lt ha hb
      · split
        · split
          · exact key3_lt ha hb hc
          · split
            · exact key3_lt ha hc hb
            · exact key3_lt hc ha hb
        · split
          · exact key3_lt hb ha hc
          · split
            · exact key3_lt hb hc ha
            · exact key3_lt hc hb ha

/-- Add `+ w * poly(y)` (note: we accumulate `target - col_sum = denom * ∑ x_i + ∑ w * (poly_nonconst)`,
    so `eval(final_tree) = denom * sumY1 N y1 + ∑ w_k * (poly_k(y) - const_k * D)
    = denom * sumY1 N y1 - rhsNum * D + ∑ w_k * poly_k(y)`!!).
    WHOA: adding `+ w * coeff(S)` directly means:
    `eval(t_after) = eval(t_before) + w * (poly(y) - const * D)`!
    Since `poly(y) ≥ 0` and `w ≥ 0`, we get `denom * sumY1 N y1 - rhsNum * D ≤ eval(final_tree) ≤ slack * D`!! -/
def stepTerm (N : Nat) (term : DualTerm) (acc : Int × ITree) : Option (Int × ITree) :=
  let (rhs, tr) := acc
  match term with
  | .atom w a b c mask =>
    if a < N && b < N && c < N && mask < 8 then
      let wi : Int := (w : Int)
      match mask with
      | 7 => -- x_a x_b x_c
        some (rhs, addK3 a b c wi tr)
      | 6 => -- (1 - x_a) x_b x_c = x_b x_c - x_a x_b x_c
        some (rhs, addK3 a b c (-wi) (addK2 b c wi tr))
      | 5 => -- x_a (1 - x_b) x_c
        some (rhs, addK3 a b c (-wi) (addK2 a c wi tr))
      | 3 => -- x_a x_b (1 - x_c)
        some (rhs, addK3 a b c (-wi) (addK2 a b wi tr))
      | 4 => -- (1 - x_a)(1 - x_b) x_c = x_c - x_a x_c - x_b x_c + x_a x_b x_c
        some (rhs, addK3 a b c wi (addK2 b c (-wi) (addK2 a c (-wi) (addK1 c wi tr))))
      | 2 => -- (1 - x_a) x_b (1 - x_c)
        some (rhs, addK3 a b c wi (addK2 b c (-wi) (addK2 a b (-wi) (addK1 b wi tr))))
      | 1 => -- x_a (1 - x_b)(1 - x_c)
        some (rhs, addK3 a b c wi (addK2 a c (-wi) (addK2 a b (-wi) (addK1 a wi tr))))
      | _ => -- mask = 0: (1 - x_a)(1 - x_b)(1 - x_c) = 1 - x_a - x_b - x_c + x_ab + x_ac + x_bc - x_abc
        some (rhs + wi,
          addK3 a b c (-wi) (addK2 b c wi (addK2 a c wi (addK2 a b wi
            (addK1 c (-wi) (addK1 b (-wi) (addK1 a (-wi) tr)))))))
    else none
  | .ap0 w a d =>
    if 0 < d && a + 2 * d < N then
      let wi : Int := (w : Int)
      some (rhs + 2 * wi,
        addK1 (a + 2 * d) (-wi) (addK1 (a + d) (-wi) (addK1 a (-wi) tr)))
    else none
  | .ap2 w a d u v fk =>
    if 0 < d && a + 2 * d < N && u < N && v < N && fk < 4 then
      let wi : Int := (w : Int)
      let b := a + d
      let c := a + 2 * d
      match fk with
      | 0 => -- 2 y2 u v - y3 a u v - y3 b u v - y3 c u v
        some (rhs,
          addK3 c u v (-wi) (addK3 b u v (-wi) (addK3 a u v (-wi) (addK2 u v (2 * wi) tr))))
      | 1 => -- 2(y1 u - y2 u v) - (y2 a u - y3 a u v) - (y2 b u - y3 b u v) - (y2 c u - y3 c u v)
        some (rhs,
          addK3 c u v wi (addK2 c u (-wi)
            (addK3 b u v wi (addK2 b u (-wi)
              (addK3 a u v wi (addK2 a u (-wi)
                (addK2 u v (-2 * wi) (addK1 u (2 * wi) tr))))))))
      | 2 => -- 2(y1 v - y2 u v) - (y2 a v - y3 a u v) - (y2 b v - y3 b u v) - (y2 c v - y3 c u v)
        some (rhs,
          addK3 c u v wi (addK2 c v (-wi)
            (addK3 b u v wi (addK2 b v (-wi)
              (addK3 a u v wi (addK2 a v (-wi)
                (addK2 u v (-2 * wi) (addK1 v (2 * wi) tr))))))))
      | _ => -- fk = 3: 2(1 - x_u - x_v + x_uv) - sum_{x in {a,b,c}} (x - x_xu - x_xv + x_xuv)
        some (rhs + 2 * wi,
          addK3 c u v (-wi) (addK2 c v wi (addK2 c u wi (addK1 c (-wi)
            (addK3 b u v (-wi) (addK2 b v wi (addK2 b u wi (addK1 b (-wi)
              (addK3 a u v (-wi) (addK2 a v wi (addK2 a u wi (addK1 a (-wi)
                (addK2 u v (2 * wi) (addK1 v (-2 * wi) (addK1 u (-2 * wi) tr)))))))))))))))
    else none

set_option linter.unusedVariables false in
private theorem eval_addK1 {N D a : Nat} {c : Int} {t : ITree}
    {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (hN : N ≤ 31) (ha : a < N) (hwf : ITree.WF 15 t) :
    ITree.eval (evalKey y1 y2 y3) 15 (addK1 a c t) =
      ITree.eval (evalKey y1 y2 y3) 15 t + c * y1 a := by
  unfold addK1
  rw [ITree.eval_add 15 _ _ _ _ hwf (key1_lt (by omega)), evalKey_key1 (by omega)]

private theorem eval_addK2 {N D a b : Nat} {c : Int} {t : ITree}
    {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible N D y1 y2 y3) (hN : N ≤ 31) (ha : a < N) (hb : b < N)
    (hwf : ITree.WF 15 t) :
    ITree.eval (evalKey y1 y2 y3) 15 (addK2 a b c t) =
      ITree.eval (evalKey y1 y2 y3) 15 t + c * y2 a b := by
  unfold addK2
  rw [ITree.eval_add 15 _ _ _ _ hwf (keySort2_lt (by omega) (by omega)),
    evalKey_keySort2 h hN ha hb]

private theorem eval_addK3 {N D a b c : Nat} {v : Int} {t : ITree}
    {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible N D y1 y2 y3) (hN : N ≤ 31) (ha : a < N) (hb : b < N) (hc : c < N)
    (hwf : ITree.WF 15 t) :
    ITree.eval (evalKey y1 y2 y3) 15 (addK3 a b c v t) =
      ITree.eval (evalKey y1 y2 y3) 15 t + v * y3 a b c := by
  unfold addK3
  rw [ITree.eval_add 15 _ _ _ _ hwf (keySort3_lt (by omega) (by omega) (by omega)),
    evalKey_keySort3 h hN ha hb hc]

private theorem wf_addK1 {a : Nat} {c : Int} {t : ITree} (hwf : ITree.WF 15 t) :
    ITree.WF 15 (addK1 a c t) := ITree.wf_add 15 _ _ _ hwf
private theorem wf_addK2 {a b : Nat} {c : Int} {t : ITree} (hwf : ITree.WF 15 t) :
    ITree.WF 15 (addK2 a b c t) := ITree.wf_add 15 _ _ _ hwf
private theorem wf_addK3 {a b c : Nat} {v : Int} {t : ITree} (hwf : ITree.WF 15 t) :
    ITree.WF 15 (addK3 a b c v t) := ITree.wf_add 15 _ _ _ hwf

/-- Helper: every stepTerm adds a nonnegative multiple of a valid `SA2FullFeasible` inequality,
    so `eval(tr') + rhs' * D ≥ eval(tr) + rhs * D` (i.e. `eval(tr) - rhs * D ≤ eval(tr') - rhs' * D`...
    wait: since `poly(y) = const * D + nonconst(y) ≥ 0`, we have
    `eval(tr') + rhs' * D = eval(tr) + rhs * D + w * poly(y) ≥ eval(tr) + rhs * D`!!). -/
theorem stepTerm_sound {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3) (hN : N ≤ 31)
    (term : DualTerm) (rhs rhs' : Int) (tr tr' : ITree) (hwf : ITree.WF 15 tr)
    (hstep : stepTerm N term (rhs, tr) = some (rhs', tr')) :
    ITree.WF 15 tr' ∧
      ITree.eval (evalKey y1 y2 y3) 15 tr + rhs * (D : Int) ≤
        ITree.eval (evalKey y1 y2 y3) 15 tr' + rhs' * (D : Int) := by
  have sym12 := h.y3_symm12
  have sym23 := h.y3_symm23
  have sym2 := h.y2_symm
  cases term with
  | atom w a b c mask =>
    simp only [stepTerm] at hstep
    by_cases hcond : (a < N && b < N && c < N && mask < 8) = true
    · simp only [hcond, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨ha, hb⟩, hc⟩, hmask⟩
      have hwnn : (0 : Int) ≤ (w : Int) := by omega
      match mask with
      | 7 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 hwf, ?_⟩
        rw [eval_addK3 h hN ha hb hc hwf]
        have hp := Int.mul_nonneg hwnn (h.atom111 a b c ha hb hc)
        omega
      | 6 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 hwf), ?_⟩
        rw [eval_addK3 h hN ha hb hc (wf_addK2 hwf), eval_addK2 h hN hb hc hwf]
        have ha6 := h.atom110 b c a hb hc ha
        have hs : y3 b c a = y3 a b c := by
          rw [sym23 b c a hb hc ha, sym12 b a c hb ha hc]
        rw [hs] at ha6
        have hp := Int.mul_nonneg hwnn ha6
        simp only [Int.mul_sub, Int.neg_mul] at hp ⊢
        omega
      | 5 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 hwf), ?_⟩
        rw [eval_addK3 h hN ha hb hc (wf_addK2 hwf), eval_addK2 h hN ha hc hwf]
        have ha5 := h.atom110 a c b ha hc hb
        rw [sym23 a c b ha hc hb] at ha5
        have hp := Int.mul_nonneg hwnn ha5
        simp only [Int.mul_sub, Int.neg_mul] at hp ⊢
        omega
      | 3 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 hwf), ?_⟩
        rw [eval_addK3 h hN ha hb hc (wf_addK2 hwf), eval_addK2 h hN ha hb hwf]
        have ha3 := h.atom110 a b c ha hb hc
        have hp := Int.mul_nonneg hwnn ha3
        simp only [Int.mul_sub, Int.neg_mul] at hp ⊢
        omega
      | 4 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))), ?_⟩
        rw [eval_addK3 h hN ha hb hc (wf_addK2 (wf_addK2 (wf_addK1 hwf))),
          eval_addK2 h hN hb hc (wf_addK2 (wf_addK1 hwf)),
          eval_addK2 h hN ha hc (wf_addK1 hwf),
          eval_addK1 (D := D) hN hc hwf]
        have ha4 := h.atom100 c a b hc ha hb
        have hs1 : y2 c a = y2 a c := sym2 c a hc ha
        have hs2 : y2 c b = y2 b c := sym2 c b hc hb
        have hs3 : y3 c a b = y3 a b c := by
          rw [sym12 c a b hc ha hb, sym23 a c b ha hc hb]
        rw [hs1, hs2, hs3] at ha4
        have hp := Int.mul_nonneg hwnn ha4
        simp only [Int.mul_add, Int.mul_sub, Int.neg_mul] at hp ⊢
        omega
      | 2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))), ?_⟩
        rw [eval_addK3 h hN ha hb hc (wf_addK2 (wf_addK2 (wf_addK1 hwf))),
          eval_addK2 h hN hb hc (wf_addK2 (wf_addK1 hwf)),
          eval_addK2 h hN ha hb (wf_addK1 hwf),
          eval_addK1 (D := D) hN hb hwf]
        have ha2 := h.atom100 b a c hb ha hc
        rw [sym2 b a hb ha, sym12 b a c hb ha hc] at ha2
        have hp := Int.mul_nonneg hwnn ha2
        simp only [Int.mul_add, Int.mul_sub, Int.neg_mul] at hp ⊢
        omega
      | 1 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))), ?_⟩
        rw [eval_addK3 h hN ha hb hc (wf_addK2 (wf_addK2 (wf_addK1 hwf))),
          eval_addK2 h hN ha hc (wf_addK2 (wf_addK1 hwf)),
          eval_addK2 h hN ha hb (wf_addK1 hwf),
          eval_addK1 (D := D) hN ha hwf]
        have ha1 := h.atom100 a b c ha hb hc
        have hp := Int.mul_nonneg hwnn ha1
        simp only [Int.mul_add, Int.mul_sub, Int.neg_mul] at hp ⊢
        omega
      | 0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 (wf_addK2 (wf_addK2 (wf_addK1 (wf_addK1 (wf_addK1 hwf)))))), ?_⟩
        rw [eval_addK3 h hN ha hb hc _, eval_addK2 h hN hb hc _, eval_addK2 h hN ha hc _,
          eval_addK2 h hN ha hb _, eval_addK1 (D := D) hN hc _, eval_addK1 (D := D) hN hb _,
          eval_addK1 (D := D) hN ha hwf]
        · have ha0 := h.atom000 a b c ha hb hc
          have hp := Int.mul_nonneg hwnn ha0
          simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.neg_mul] at hp ⊢
          omega
        · exact wf_addK1 hwf
        · exact wf_addK1 (wf_addK1 hwf)
        · exact wf_addK1 (wf_addK1 (wf_addK1 hwf))
        · exact wf_addK2 (wf_addK1 (wf_addK1 (wf_addK1 hwf)))
        · exact wf_addK2 (wf_addK2 (wf_addK1 (wf_addK1 (wf_addK1 hwf))))
        · exact wf_addK2 (wf_addK2 (wf_addK2 (wf_addK1 (wf_addK1 (wf_addK1 hwf)))))
      | _ + 8 => omega
    · simp [hcond] at hstep
  | ap0 w a d =>
    simp only [stepTerm] at hstep
    by_cases hcond : (0 < d && a + 2 * d < N) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hd, hlt⟩
      refine ⟨wf_addK1 (wf_addK1 (wf_addK1 hwf)), ?_⟩
      rw [eval_addK1 (D := D) hN (by omega) (wf_addK1 (wf_addK1 hwf)),
        eval_addK1 (D := D) hN (by omega) (wf_addK1 hwf),
        eval_addK1 (D := D) hN (by omega) hwf]
      have hedge := h.ap_edge a d hd hlt
      have hp := Int.mul_nonneg (show (0 : Int) ≤ (w : Int) by omega)
        (show 0 ≤ 2 * (D : Int) - y1 a - y1 (a + d) - y1 (a + 2 * d) by omega)
      simp only [Int.mul_sub, Int.add_mul, Int.neg_mul] at hp ⊢
      have hm2 : (w : Int) * (2 * (D : Int)) = 2 * (w : Int) * (D : Int) := by ac_rfl
      rw [hm2] at hp
      omega
    · simp [hcond] at hstep
  | ap2 w a d u v fk =>
    simp only [stepTerm] at hstep
    by_cases hcond : (0 < d && a + 2 * d < N && u < N && v < N && fk < 4) = true
    · simp only [hcond, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hd, hlt⟩, hu⟩, hv⟩, hfk⟩
      have hwnn : (0 : Int) ≤ (w : Int) := by omega
      have ha : a < N := by omega
      have hb : a + d < N := by omega
      have hc : a + 2 * d < N := by omega
      match fk with
      | 0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK3 (wf_addK3 (wf_addK2 hwf))), ?_⟩
        rw [eval_addK3 h hN hc hu hv (wf_addK3 (wf_addK3 (wf_addK2 hwf))),
          eval_addK3 h hN hb hu hv (wf_addK3 (wf_addK2 hwf)),
          eval_addK3 h hN ha hu hv (wf_addK2 hwf),
          eval_addK2 h hN hu hv hwf]
        have h11 := h.ap2_11 a d u v hd hlt hu hv
        have hp := Int.mul_nonneg hwnn h11
        simp only [Int.mul_sub, Int.neg_mul] at hp ⊢
        have hm2 : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
        rw [hm2] at hp
        omega
      | 1 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))))))), ?_⟩
        rw [eval_addK3 h hN hc hu hv _, eval_addK2 h hN hc hu _,
          eval_addK3 h hN hb hu hv _, eval_addK2 h hN hb hu _,
          eval_addK3 h hN ha hu hv _, eval_addK2 h hN ha hu _,
          eval_addK2 h hN hu hv _, eval_addK1 (D := D) hN hu hwf]
        · have h10 := h.ap2_10 a d u v hd hlt hu hv
          have hp := Int.mul_nonneg hwnn h10
          simp only [Int.mul_sub, Int.neg_mul] at hp ⊢
          have e1 : (w : Int) * (2 * y1 u) = 2 * (w : Int) * y1 u := by ac_rfl
          have e2 : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
          rw [e1, e2] at hp
          omega
        · exact wf_addK1 hwf
        · exact wf_addK2 (wf_addK1 hwf)
        · exact wf_addK2 (wf_addK2 (wf_addK1 hwf))
        · exact wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf)))
        · exact wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))))
        · exact wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf)))))
        · exact wf_addK2 (wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))))))
      | 2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))))))), ?_⟩
        rw [eval_addK3 h hN hc hu hv _, eval_addK2 h hN hc hv _,
          eval_addK3 h hN hb hu hv _, eval_addK2 h hN hb hv _,
          eval_addK3 h hN ha hu hv _, eval_addK2 h hN ha hv _,
          eval_addK2 h hN hu hv _, eval_addK1 (D := D) hN hv hwf]
        · have h01 := h.ap2_01 a d u v hd hlt hu hv
          have hp := Int.mul_nonneg hwnn h01
          simp only [Int.mul_sub, Int.neg_mul] at hp ⊢
          have e1 : (w : Int) * (2 * y1 v) = 2 * (w : Int) * y1 v := by ac_rfl
          have e2 : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
          rw [e1, e2] at hp
          omega
        · exact wf_addK1 hwf
        · exact wf_addK2 (wf_addK1 hwf)
        · exact wf_addK2 (wf_addK2 (wf_addK1 hwf))
        · exact wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf)))
        · exact wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))))
        · exact wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf)))))
        · exact wf_addK2 (wf_addK3 (wf_addK2 (wf_addK3 (wf_addK2 (wf_addK2 (wf_addK1 hwf))))))
      | 3 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        have wf1 := wf_addK1 (a := u) (c := -2 * (w : Int)) hwf
        have wf2 := wf_addK1 (a := v) (c := -2 * (w : Int)) wf1
        have wf3 := wf_addK2 (a := u) (b := v) (c := 2 * (w : Int)) wf2
        have wf4 := wf_addK1 (a := a) (c := -(w : Int)) wf3
        have wf5 := wf_addK2 (a := a) (b := u) (c := (w : Int)) wf4
        have wf6 := wf_addK2 (a := a) (b := v) (c := (w : Int)) wf5
        have wf7 := wf_addK3 (a := a) (b := u) (c := v) (v := -(w : Int)) wf6
        have wf8 := wf_addK1 (a := a + d) (c := -(w : Int)) wf7
        have wf9 := wf_addK2 (a := a + d) (b := u) (c := (w : Int)) wf8
        have wf10 := wf_addK2 (a := a + d) (b := v) (c := (w : Int)) wf9
        have wf11 := wf_addK3 (a := a + d) (b := u) (c := v) (v := -(w : Int)) wf10
        have wf12 := wf_addK1 (a := a + 2 * d) (c := -(w : Int)) wf11
        have wf13 := wf_addK2 (a := a + 2 * d) (b := u) (c := (w : Int)) wf12
        have wf14 := wf_addK2 (a := a + 2 * d) (b := v) (c := (w : Int)) wf13
        have wf15 := wf_addK3 (a := a + 2 * d) (b := u) (c := v) (v := -(w : Int)) wf14
        refine ⟨wf15, ?_⟩
        rw [eval_addK3 h hN hc hu hv wf14, eval_addK2 h hN hc hv wf13, eval_addK2 h hN hc hu wf12,
          eval_addK1 (D := D) hN hc wf11, eval_addK3 h hN hb hu hv wf10, eval_addK2 h hN hb hv wf9,
          eval_addK2 h hN hb hu wf8, eval_addK1 (D := D) hN hb wf7, eval_addK3 h hN ha hu hv wf6,
          eval_addK2 h hN ha hv wf5, eval_addK2 h hN ha hu wf4, eval_addK1 (D := D) hN ha wf3,
          eval_addK2 h hN hu hv wf2, eval_addK1 (D := D) hN hv wf1, eval_addK1 (D := D) hN hu hwf]
        have h00 := h.ap2_00 a d u v hd hlt hu hv
        have hp := Int.mul_nonneg hwnn h00
        simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.neg_mul] at hp ⊢
        have e0 : (w : Int) * (2 * (D : Int)) = 2 * (w : Int) * (D : Int) := by ac_rfl
        have e1 : (w : Int) * (2 * y1 u) = 2 * (w : Int) * y1 u := by ac_rfl
        have e2 : (w : Int) * (2 * y1 v) = 2 * (w : Int) * y1 v := by ac_rfl
        have e3 : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
        rw [e0, e1, e2, e3] at hp
        omega
      | _ + 4 => omega
    · simp [hcond] at hstep

/-- Initialize trie with `+ denom * y1 i` for all `i < N`. -/
def initObjectiveTree : Nat → Int → ITree
  | 0, _ => .empty
  | n + 1, denom => addK1 n denom (initObjectiveTree n denom)

theorem wf_initObjectiveTree (n : Nat) (denom : Int) :
    ITree.WF 15 (initObjectiveTree n denom) := by
  induction n with
  | zero => trivial
  | succ n ih => exact wf_addK1 ih

theorem eval_initObjectiveTree {N : Nat} (n : Nat) (hn : n ≤ N) (hN : N ≤ 31) (denom : Int)
    (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int) :
    ITree.eval (evalKey y1 y2 y3) 15 (initObjectiveTree n denom) = denom * sumY1 n y1 := by
  induction n with
  | zero => simp [initObjectiveTree, ITree.eval, sumY1, sumR]
  | succ n ih =>
    simp only [initObjectiveTree, sumY1, sumR] at ih ⊢
    rw [eval_addK1 (D := 1) (N := N) hN (by omega) (wf_initObjectiveTree n denom),
      ih (by omega), Int.mul_add]

/-- Fold all dual terms sequentially through `stepTerm`. -/
def runTerms (N : Nat) : List DualTerm → Int × ITree → Option (Int × ITree)
  | [], acc => some acc
  | tm :: tms, acc =>
    match stepTerm N tm acc with
    | none => none
    | some acc' => runTerms N tms acc'

theorem runTerms_sound {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3) (hN : N ≤ 31)
    (terms : List DualTerm) :
    ∀ (rhs rhs' : Int) (tr tr' : ITree), ITree.WF 15 tr →
      runTerms N terms (rhs, tr) = some (rhs', tr') →
      ITree.WF 15 tr' ∧
        ITree.eval (evalKey y1 y2 y3) 15 tr + rhs * (D : Int) ≤
          ITree.eval (evalKey y1 y2 y3) 15 tr' + rhs' * (D : Int) := by
  induction terms with
  | nil =>
    intro rhs rhs' tr tr' hwf hr
    simp only [runTerms, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨hwf, Int.le_refl _⟩
  | cons tm tms ih =>
    intro rhs rhs' tr tr' hwf hr
    simp only [runTerms] at hr
    cases hs : stepTerm N tm (rhs, tr) with
    | none => rw [hs] at hr; simp at hr
    | some mid =>
      rw [hs] at hr
      obtain ⟨hwf1, hle1⟩ := stepTerm_sound h hN tm rhs mid.1 tr mid.2 hwf hs
      obtain ⟨hwf2, hle2⟩ := ih mid.1 rhs' mid.2 tr' hwf1 hr
      exact ⟨hwf2, Int.le_trans hle1 hle2⟩

/-- Master computable dual certificate checker for `SA2FullFeasible N`:
    verifies `N ≤ 31`, `denom > 0`, every dual term valid, exact residual slack over `[0, D]`,
    and `rhs + slack ≤ upperNum`! -/
def verifySA2Cert (N : Nat) (denom upperNum : Int) (terms : List DualTerm) : Bool :=
  if N ≤ 31 && denom > 0 then
    match runTerms N terms (0, initObjectiveTree N denom) with
    | none => false
    | some (rhs, tr) =>
      match ITree.slackCheck N 15 0 1 tr with
      | none => false
      | some sl => decide (rhs + sl ≤ upperNum)
  else false

/-- **MASTER KERNEL SOUNDNESS THEOREM FOR FULL ROUND-2 SHERALI-ADAMS DUAL CERTIFICATES**:
    If `verifySA2Cert N denom upperNum terms = true` (checked purely by kernel `by decide`),
    then for EVERY `D > 0` and EVERY `SA2FullFeasible N D y1 y2 y3`:
    `denom * sumY1 N y1 ≤ upperNum * D`.
    Zero Mathlib, zero `Classical.choice`, zero `native_decide`. -/
theorem sa2Full_upper_of_cert {N : Nat} {denom upperNum : Int} {terms : List DualTerm}
    (hcert : verifySA2Cert N denom upperNum terms = true)
    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible N D y1 y2 y3) :
    denom * sumY1 N y1 ≤ upperNum * (D : Int) := by
  unfold verifySA2Cert at hcert
  by_cases hpre : (N ≤ 31 && denom > 0) = true
  · simp only [hpre, ↓reduceIte] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
    rcases hpre with ⟨hN, hden⟩
    cases hrun : runTerms N terms (0, initObjectiveTree N denom) with
    | none => rw [hrun] at hcert; cases hcert
    | some res =>
      rcases res with ⟨rhs0, tr0⟩
      rw [hrun] at hcert
      dsimp only at hcert
      cases hsl : ITree.slackCheck N 15 0 1 tr0 with
      | none => rw [hsl] at hcert; cases hcert
      | some sl =>
        rw [hsl] at hcert
        simp only [decide_eq_true_eq] at hcert
        obtain ⟨_, hstep⟩ := runTerms_sound h hN terms 0 rhs0 (initObjectiveTree N denom) tr0
          (wf_initObjectiveTree N denom) hrun
        rw [eval_initObjectiveTree N (Nat.le_refl N) hN denom y1 y2 y3, Int.zero_mul, Int.add_zero] at hstep
        have hslack := ITree.slackCheck_sound h 15 0 1 tr0 sl hsl
        have heq_fn : (fun j => evalKey y1 y2 y3 (0 + 1 * j)) = evalKey y1 y2 y3 := by
          funext j; simp
        rw [heq_fn] at hslack
        have hD_nn : (0 : Int) ≤ (D : Int) := by omega
        have hub := Int.mul_le_mul_of_nonneg_right hcert hD_nn
        rw [Int.add_mul] at hub
        omega
  · simp [hpre] at hcert

/-- Helper to convert a verified `(denom, upperNum)` bound into `Q27 = 270,000,000` scale. -/
theorem sa2Full_Q27_of_cert {N : Nat} {denom upperNum C : Int} {terms : List DualTerm}
    (hcert : verifySA2Cert N denom upperNum terms = true)
    (hpos : 0 < denom) (hscale : Q27 * upperNum ≤ C * denom)
    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible N D y1 y2 y3) :
    Q27 * sumY1 N y1 ≤ C * (D : Int) := by
  have h1 := sa2Full_upper_of_cert hcert h
  have hqnn : (0 : Int) ≤ Q27 := by decide
  have h2 := Int.mul_le_mul_of_nonneg_left h1 hqnn
  have h3 := Int.mul_le_mul_of_nonneg_right hscale (show (0 : Int) ≤ (D : Int) by omega)
  have hL : Q27 * (denom * sumY1 N y1) = denom * (Q27 * sumY1 N y1) := by ac_rfl
  have hM : Q27 * (upperNum * (D : Int)) = Q27 * upperNum * (D : Int) := (Int.mul_assoc _ _ _).symm
  have hR : C * denom * (D : Int) = denom * (C * (D : Int)) := by ac_rfl
  rw [hL, hM] at h2
  rw [hR] at h3
  have hcomb := Int.le_trans h2 h3
  exact Int.le_of_mul_le_mul_left hcomb hpos

end SA2FullCertEngine
