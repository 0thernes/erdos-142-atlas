-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
# Unconditional Higher-k Roth Escape (`k = 6, D = 5` at `11/15` vs `D = 6` at `5/7`)
# and Complete Exact 6-Term Bounded-Difference Ladder (`1 ≤ D ≤ 6`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-`Classical.choice` (`[propext, Quot.sound]` only)
self-contained Lean 4.35.0 kernel proof generalizing the strict-prefix BST potential engine to
6-term progressions (`5D`-bit suffix masks):

1. **Complete Exact 6-Term Ladder (`1 ≤ D ≤ 6`)** (`density_k6_D1`..`density_k6_D6`):
   * `β₆(1) = 5/6` (`5`-state BST, `6 * ones ≤ 5 * len + 5`)
   * `β₆(2) = β₆(3) = β₆(4) = 4/5` (`17/22/27`-state BSTs, `5 * ones ≤ 4 * len + 6`)
   * `β₆(5) = 11/15` (`1343`-state BST, `15 * ones ≤ 11 * len + 44`, hidden period-30 Roth escape)
   * `β₆(6) = 5/7` (`3424`-state BST, `7 * ones ≤ 5 * len + 24`, cyclic period-7)
2. **Unconditional Machine-Checked Higher-k Roth Escape** (`k6_d5_roth_escape`):
   * Proves `max_{P ≥ 6} |A|/P = 5/7` over ALL globally 6-AP-free cyclic sets of period `P ≥ 6`,
   * Proves `β₆(5) = 11/15` strictly beats the all-period cyclic optimum `5/7` by `2/105`,
   * Exhibits an explicit step-6 6-AP inside the maximizing period-30 word.
3. **New `k = 6, D = 7` Hidden Period-50 Roth Escape Witness** (`k6_d7_period50_lower`):
   * Kernel-checks the CaDiCaL-discovered 34-site period-50 word (`17/25 = 0.68 > 2/3`),
   * Proves `17 * n ≤ 25 * (periodicWord resK6D7 50 n).count true`, avoids steps `1..7`, and contains an explicit step-8 6-AP.
-/

namespace K6RothEscape

/-! ### 0. Self-Contained Cutoff Density, Strict-Prefix Reduction, BST & Periodic Word Primitives -/

def Admissible (k D : Nat) (w : List Bool) : Prop :=
  ∀ start d : Nat, 0 < d → d ≤ D →
    ¬ (∀ j : Fin k, w[start + j.val * d]? = some true)

theorem admissible_smaller_cutoff {k d D : Nat} {w : List Bool}
    (h : Admissible k D w) (le : d ≤ D) : Admissible k d w := by
  intro start step positive bounded
  exact h start step positive (Nat.le_trans bounded le)

def IsDensity (k D a b : Nat) : Prop :=
  0 < b ∧ ∀ t : Nat, 0 < t → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (∀ w : List Bool, w.length = n → Admissible k D w →
      t * (b * w.count true) ≤ t * (a * n) + b * n) ∧
    (∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      t * (a * n) ≤ t * (b * w.count true) + b * n)

theorem of_finite_bounds {k D a b upperError lowerError : Nat} (hb : 0 < b)
    (upper : ∀ w, Admissible k D w → b * w.count true ≤ a * w.length + upperError)
    (lower : ∀ n, ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      a * n ≤ b * w.count true + lowerError) : IsDensity k D a b := by
  refine ⟨hb, fun t _ => ⟨t * max upperError lowerError, ?_⟩⟩
  intro n hn
  have hbn : n ≤ b * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ b by omega)
  have err (c : Nat) (hc : c ≤ max upperError lowerError) : t * c ≤ b * n :=
    Nat.le_trans (Nat.mul_le_mul_left t hc) (Nat.le_trans hn hbn)
  constructor
  · intro w hw legal
    have scaled := Nat.mul_le_mul_left t (upper w legal)
    rw [hw, Nat.mul_add] at scaled
    exact Nat.le_trans scaled (Nat.add_le_add_left (err _ (Nat.le_max_left _ _)) _)
  · obtain ⟨w, hw, legal, h⟩ := lower n
    have scaled := Nat.mul_le_mul_left t h
    rw [Nat.mul_add] at scaled
    exact ⟨w, hw, legal, Nat.le_trans scaled
      (Nat.add_le_add_left (err _ (Nat.le_max_right _ _)) _)⟩

def score (p q : Nat) (w : List Bool) : Int :=
  (q : Int) * (w.count true : Int) - (p : Int) * (w.length : Int)

theorem score_append (p q : Nat) (u v : List Bool) :
    score p q (u ++ v) = score p q u + score p q v := by
  simp only [score, List.count_append, List.length_append, Int.natCast_add, Int.mul_add]
  omega

private theorem admissible_suffix {k D : Nat} {u v : List Bool}
    (h : Admissible k D (u ++ v)) : Admissible k D v := by
  intro start d hd hD hall
  apply h (u.length + start) d hd hD
  intro j
  have hget : (u ++ v)[u.length + start + j.val * d]? = v[start + j.val * d]? := by
    have hidx : u.length + start + j.val * d = u.length + (start + j.val * d) := by omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right u.length _)]
    simp
  rw [hget]
  exact hall j

def StrictPrefix (p q : Nat) (w : List Bool) : Prop :=
  ∀ u v : List Bool, w = u ++ v → u ≠ [] → 0 < score p q u

private def findNonposPrefix (p q : Nat) (w : List Bool) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
    match findNonposPrefix p q w m with
    | some i => some i
    | none => if decide (0 < score p q (w.take (m + 1))) then none else some (m + 1)

private theorem findNonposPrefix_none {p q : Nat} {w : List Bool} :
    ∀ m, findNonposPrefix p q w m = none → ∀ i, 1 ≤ i → i ≤ m → 0 < score p q (w.take i) := by
  intro m h i hi1 him
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [findNonposPrefix] at h
    cases hrec : findNonposPrefix p q w m with
    | some j => rw [hrec] at h; cases h
    | none =>
      rw [hrec] at h
      by_cases hpos : 0 < score p q (w.take (m + 1))
      · by_cases heq : i = m + 1
        · subst heq; exact hpos
        · exact ih hrec (by omega)
      · simp [hpos] at h

private theorem findNonposPrefix_some {p q : Nat} {w : List Bool} :
    ∀ m i, findNonposPrefix p q w m = some i →
      1 ≤ i ∧ i ≤ m ∧ score p q (w.take i) ≤ 0 := by
  intro m i h
  induction m with
  | zero => cases h
  | succ m ih =>
    simp only [findNonposPrefix] at h
    cases hrec : findNonposPrefix p q w m with
    | some j =>
      rw [hrec] at h
      injection h with hji
      subst hji
      have ⟨h1, h2, h3⟩ := ih hrec
      exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
    | none =>
      rw [hrec] at h
      by_cases hpos : 0 < score p q (w.take (m + 1))
      · simp [hpos] at h
      · simp [hpos] at h
        subst h
        exact ⟨by omega, Nat.le_refl _, by omega⟩

private theorem split_prefix_case (p q : Nat) (w : List Bool) :
    StrictPrefix p q w ∨ ∃ u v : List Bool, w = u ++ v ∧ u ≠ [] ∧ score p q u ≤ 0 := by
  cases h : findNonposPrefix p q w w.length with
  | none =>
    left
    intro u v huv hne
    have hlen : u.length ≤ w.length := by rw [huv, List.length_append]; omega
    have hpos : 1 ≤ u.length := by
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have htake : w.take u.length = u := by rw [huv, List.take_left]
    rw [← htake]
    exact findNonposPrefix_none w.length h u.length hpos hlen
  | some i =>
    right
    have ⟨h1, h2, hscore⟩ := findNonposPrefix_some w.length i h
    refine ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, ?_, hscore⟩
    intro hnil
    have hlen : (w.take i).length = 0 := by rw [hnil]; rfl
    rw [List.length_take] at hlen
    omega

private theorem strict_prefix_reduction {k D p q : Nat} {M : Int}
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ M) :
    ∀ w : List Bool, Admissible k D w → score p q w ≤ M := by
  intro w
  suffices hlen : ∀ n (w : List Bool), w.length ≤ n → Admissible k D w → score p q w ≤ M by
    exact hlen w.length w (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hle hadm
    cases w with
    | nil =>
      apply hP [] hadm
      intro u v huv hne
      cases u with
      | nil => exact absurd rfl hne
      | cons _ _ => cases huv
    | cons _ _ => simp at hle
  | succ n ih =>
    intro w hle hadm
    cases split_prefix_case p q w with
    | inl hsp => exact hP w hadm hsp
    | inr hex =>
      obtain ⟨u, v, huv, hne, hu⟩ := hex
      have hulen : 1 ≤ u.length := by
        cases u with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hvlen : v.length ≤ n := by
        have : w.length = u.length + v.length := by rw [huv, List.length_append]
        omega
      have hvadm : Admissible k D v := admissible_suffix (huv ▸ hadm)
      have hv := ih v hvlen hvadm
      rw [huv, score_append]
      omega

theorem affine_bound_of_strict_prefix {k D p q M : Nat}
    (hP : ∀ w : List Bool, Admissible k D w → StrictPrefix p q w → score p q w ≤ (M : Int)) :
    ∀ w : List Bool, Admissible k D w → q * w.count true ≤ p * w.length + M := by
  intro w hadm
  have h := strict_prefix_reduction hP w hadm
  simp only [score] at h
  omega

inductive BST where
  | E : BST
  | N (k v : Nat) (l r : BST) : BST

def lookup : BST → Nat → Nat
  | BST.E, _ => 0
  | BST.N k v l r, x =>
    if x < k then lookup l x
    else if k < x then lookup r x
    else v

def bitAt (m p2 : Nat) : Bool := (m / p2) % 2 == 1

def checkAll (p q M modMask : Nat) (ok1Fn : Nat → Bool) (root : BST) : BST → Bool
  | BST.E => true
  | BST.N m v l r =>
    decide (v ≤ M) &&
    (if p < v then decide (v - p ≤ lookup root ((2 * m) % modMask)) else true) &&
    (if ok1Fn m then decide (v + q - p ≤ lookup root ((2 * m + 1) % modMask)) else true) &&
    checkAll p q M modMask ok1Fn root l &&
    checkAll p q M modMask ok1Fn root r

def periodicWord (S : List Nat) (period n : Nat) : List Bool :=
  (List.range n).map fun i => S.contains (i % period)

theorem periodic_at {S : List Nat} {p n i : Nat} :
    (periodicWord S p n)[i]? = some true ↔ i < n ∧ i % p ∈ S := by
  by_cases hi : i < n <;> simp [periodicWord, hi]

private theorem period_count {S : List Nat} {p : Nat} (distinct : S.Nodup)
    (bound : ∀ x ∈ S, x < p) : (periodicWord S p p).count true = S.length := by
  let q := (List.range p).filter S.contains
  have fwd : q ⊆ S := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have back : S ⊆ q := fun x hx =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (bound x hx), List.contains_iff_mem.mpr hx⟩
  have eq : q.length = S.length := Nat.le_antisymm
    ((List.Nodup.sublist List.filter_sublist List.nodup_range).length_le_of_subset fwd)
    (distinct.length_le_of_subset back)
  have same : periodicWord S p p = (List.range p).map S.contains := by
    apply List.map_congr_left
    intro i hi
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  rw [same, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rw [← eq]
  congr 1

theorem count_periods {p : Nat} {S : List Nat} (distinct : S.Nodup)
    (bound : ∀ x ∈ S, x < p) (q : Nat) :
    (periodicWord S p (q * p)).count true = q * S.length := by
  induction q with
  | zero => simp [periodicWord]
  | succ q ih =>
    have periodic : (List.range p).map (fun x => S.contains ((q * p + x) % p)) =
        periodicWord S p p := by simp [periodicWord, Nat.add_mod]
    rw [Nat.succ_mul, periodicWord, List.range_add, List.map_append, List.map_map]
    change ((periodicWord S p (q * p)) ++
      (List.range p).map (fun x => S.contains ((q * p + x) % p))).count true = _
    rw [periodic, List.count_append, ih, period_count distinct bound, Nat.succ_mul]

/-! ### 1. Six-Term (`5D`-bit) Strict-Prefix Potential BST Engine -/

/-- Generic `6`-AP legality check on the `5D`-bit suffix mask `m` when appending `true`. -/
def ok1K6 (m : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    !(bitAt m (2 ^ d) && bitAt m (2 ^ (2 * d + 1)) && bitAt m (2 ^ (3 * d + 2)) &&
      bitAt m (2 ^ (4 * d + 3)) && bitAt m (2 ^ (5 * d + 4))) && ok1K6 m d

/-- Exact `5D`-bit suffix mask of a Boolean word `w` (bit 0 = most recent bit). -/
def maskOf6 (D : Nat) (w : List Bool) : Nat :=
  w.foldl (fun acc b => (2 * acc + b.toNat) % (2 ^ (5 * D))) 0

theorem maskOf6_nil (D : Nat) : maskOf6 D [] = 0 := rfl

theorem maskOf6_snoc (D : Nat) (w : List Bool) (b : Bool) :
    maskOf6 D (w ++ [b]) = (2 * maskOf6 D w + b.toNat) % (2 ^ (5 * D)) := by
  simp [maskOf6, List.foldl_append]

private theorem mod_pow2_div_mod2' (x j K : Nat) (hj : j < K) :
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
  have heven : 2 * 2 ^ (K - (j + 1)) * (x / 2 ^ K) = 2 * (2 ^ (K - (j + 1)) * (x / 2 ^ K)) := by ac_rfl
  rw [heven, Nat.mul_add_mod]

private theorem list_snoc_ind' (P : List Bool → Prop)
    (hnil : P []) (hsnoc : ∀ u b, P u → P (u ++ [b])) : ∀ w, P w := by
  intro w
  have hrev : ∀ r : List Bool, P r.reverse := by
    intro r; induction r with
    | nil => exact hnil
    | cons b rs ih => simpa [List.reverse_cons] using hsnoc rs.reverse b ih
  simpa [List.reverse_reverse] using hrev w.reverse

theorem maskOf6_bit (D : Nat) (w : List Bool) :
    ∀ j, j < 5 * D →
      (maskOf6 D w / 2 ^ j) % 2 =
        if h : j < w.length then (w[w.length - 1 - j]'(by omega)).toNat else 0 := by
  apply list_snoc_ind' (fun w => ∀ j, j < 5 * D →
      (maskOf6 D w / 2 ^ j) % 2 =
        if h : j < w.length then (w[w.length - 1 - j]'(by omega)).toNat else 0)
  · intro j _; simp [maskOf6_nil]
  · intro u b ih j hj
    rw [maskOf6_snoc, mod_pow2_div_mod2' _ j (5 * D) hj]
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one, List.length_append, List.length_singleton]
      have hb : b.toNat < 2 := by cases b <;> decide
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hlt : 0 < u.length + 1 := by omega
      simp only [hlt, ↓reduceDIte, show u.length + 1 - 1 - 0 = u.length by omega]
      rw [List.getElem_append_right (Nat.le_refl u.length)]; simp
    | succ j' =>
      have hdiv2 : (2 * maskOf6 D u + b.toNat) / 2 = maskOf6 D u := by cases b <;> simp <;> omega
      have hpow : 2 ^ (j' + 1) = 2 * 2 ^ j' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv2, ih j' (by omega)]
      simp only [List.length_append, List.length_singleton]
      by_cases hju : j' < u.length
      · have h1 : j' + 1 < u.length + 1 := by omega
        simp only [hju, h1, ↓reduceDIte]
        have hlt2 : u.length + 1 - 1 - (j' + 1) < u.length := by omega
        rw [List.getElem_append_left hlt2]
        have heq : u.length - 1 - j' = u.length + 1 - 1 - (j' + 1) := by omega
        simp only [heq]
      · have h1 : ¬ (j' + 1 < u.length + 1) := by omega
        simp only [hju, h1, ↓reduceDIte]

private theorem bitAt_true_imp_get {D : Nat} {w : List Bool} {j : Nat}
    (hj : j < 5 * D) (hb : bitAt (maskOf6 D w) (2 ^ j) = true) :
    ∃ (hlt : j < w.length), w[w.length - 1 - j] = true := by
  unfold bitAt at hb; simp only [beq_iff_eq] at hb
  rw [maskOf6_bit D w j hj] at hb
  by_cases hlt : j < w.length
  · simp only [hlt, ↓reduceDIte] at hb
    refine ⟨hlt, ?_⟩
    cases hc : w[w.length - 1 - j]
    · rw [hc] at hb; cases hb
    · rfl
  · simp [hlt] at hb

theorem ok1K6_of_admissible_append {D : Nat} {w : List Bool}
    (hadm : Admissible 6 D (w ++ [true])) :
    ∀ k, k ≤ D → ok1K6 (maskOf6 D w) k = true := by
  intro k hk
  induction k with
  | zero => rfl
  | succ d ih =>
    unfold ok1K6; rw [Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rw [Bool.not_eq_true']
    cases hp : (bitAt (maskOf6 D w) (2 ^ d) && bitAt (maskOf6 D w) (2 ^ (2 * d + 1)) &&
      bitAt (maskOf6 D w) (2 ^ (3 * d + 2)) && bitAt (maskOf6 D w) (2 ^ (4 * d + 3)) &&
      bitAt (maskOf6 D w) (2 ^ (5 * d + 4)))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true] at hp
      obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hp
      obtain ⟨l1, w1⟩ := bitAt_true_imp_get (by omega) b1
      obtain ⟨l2, w2⟩ := bitAt_true_imp_get (by omega) b2
      obtain ⟨l3, w3⟩ := bitAt_true_imp_get (by omega) b3
      obtain ⟨l4, w4⟩ := bitAt_true_imp_get (by omega) b4
      obtain ⟨l5, w5⟩ := bitAt_true_imp_get (by omega) b5
      apply hadm (w.length - 1 - (5 * d + 4)) (d + 1) (by omega) (by omega)
      intro j
      match j with
      | ⟨0, _⟩ =>
        rw [show w.length - 1 - (5 * d + 4) + 0 * (d + 1) = w.length - 1 - (5 * d + 4) by omega,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w5]
      | ⟨1, _⟩ =>
        rw [show w.length - 1 - (5 * d + 4) + 1 * (d + 1) = w.length - 1 - (4 * d + 3) by omega,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w4]
      | ⟨2, _⟩ =>
        rw [show w.length - 1 - (5 * d + 4) + 2 * (d + 1) = w.length - 1 - (3 * d + 2) by omega,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w3]
      | ⟨3, _⟩ =>
        rw [show w.length - 1 - (5 * d + 4) + 3 * (d + 1) = w.length - 1 - (2 * d + 1) by omega,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w2]
      | ⟨4, _⟩ =>
        rw [show w.length - 1 - (5 * d + 4) + 4 * (d + 1) = w.length - 1 - d by omega,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), w1]
      | ⟨5, _⟩ =>
        rw [show w.length - 1 - (5 * d + 4) + 5 * (d + 1) = w.length by omega,
          List.getElem?_append_right (Nat.le_refl w.length)]; simp

private def NodeOK6 (p q M modMask : Nat) (ok1Fn : Nat → Bool) (root : BST) (m v : Nat) : Prop :=
  v ≤ M ∧
  (p < v → v - p ≤ lookup root ((2 * m) % modMask)) ∧
  (ok1Fn m = true → v + q - p ≤ lookup root ((2 * m + 1) % modMask))

private theorem lookup_nodeOK6 {p q M modMask : Nat} {ok1Fn : Nat → Bool} {root : BST} :
    ∀ t, checkAll p q M modMask ok1Fn root t = true →
      ∀ x, 0 < lookup t x → NodeOK6 p q M modMask ok1Fn root x (lookup t x) := by
  intro t; induction t with
  | E => intro _ x hpos; simp [lookup] at hpos
  | N k v l r ihl ihr =>
    intro hchk x hpos; unfold checkAll at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hvM, h0⟩, h1⟩, hl⟩, hr⟩
    unfold lookup at hpos ⊢
    by_cases hlt1 : x < k
    · simp only [hlt1, ↓reduceIte] at hpos ⊢; exact ihl hl x hpos
    · simp only [hlt1, ↓reduceIte] at hpos ⊢
      by_cases hlt2 : k < x
      · simp only [hlt2, ↓reduceIte] at hpos ⊢; exact ihr hr x hpos
      · simp only [hlt2, ↓reduceIte] at hpos ⊢
        have hxk : x = k := by omega
        subst hxk
        refine ⟨hvM, ?_, ?_⟩
        · intro hlt; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h0; exact h0
        · intro hok; simp only [hok, ↓reduceIte, decide_eq_true_eq] at h1; exact h1

private theorem adm6_prefix {D : Nat} {u v : List Bool}
    (h : Admissible 6 D (u ++ v)) : Admissible 6 D u := by
  intro start d hd hD hall; apply h start d hd hD; intro j
  have hj := hall j
  have hlt : start + j.val * d < u.length := by
    by_cases h1 : start + j.val * d < u.length
    · exact h1
    · rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  rw [List.getElem?_append_left hlt]; exact hj

private theorem sp_prefix {p q : Nat} {u v : List Bool}
    (h : StrictPrefix p q (u ++ v)) : StrictPrefix p q u :=
  fun a b hab hne => h a (b ++ v) (by rw [hab, List.append_assoc]) hne

theorem affine_bound_of_bst_k6 {D p q M : Nat} (hD : 1 ≤ D) (hp : 0 < p) (hpq : p < q)
    (root : BST) (hbase : q - p ≤ lookup root 1)
    (hchk : checkAll p q M (2 ^ (5 * D)) (fun m => ok1K6 m D) root root = true) :
    ∀ w : List Bool, Admissible 6 D w → q * w.count true ≤ p * w.length + M := by
  apply affine_bound_of_strict_prefix (k := 6) (D := D) (p := p) (q := q) (M := M)
  have hmod1 : 1 % (2 ^ (5 * D)) = 1 := by
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ 5 ≤ 2 ^ (5 * D) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hnonempty : ∀ w : List Bool, w ≠ [] → Admissible 6 D w → StrictPrefix p q w →
      score p q w ≤ (lookup root (maskOf6 D w) : Int) ∧ 0 < lookup root (maskOf6 D w) := by
    apply list_snoc_ind' (fun w => w ≠ [] → Admissible 6 D w → StrictPrefix p q w →
      score p q w ≤ (lookup root (maskOf6 D w) : Int) ∧ 0 < lookup root (maskOf6 D w))
    · intro hne; exact absurd rfl hne
    · intro u b ih _ hadm hsp
      cases u with
      | nil =>
        have hpos1 : 0 < score p q [b] := hsp [b] [] (by simp) (by simp)
        cases b with
        | false => simp [score] at hpos1; omega
        | true =>
          simp only [List.nil_append]
          have hm1 : maskOf6 D [true] = 1 := by
            simp only [maskOf6, List.foldl_cons, List.foldl_nil, Bool.toNat_true, Nat.mul_zero,
              Nat.zero_add, hmod1]
          rw [hm1, show score p q [true] = (q : Int) - (p : Int) by simp [score]]; omega
      | cons a rest =>
        obtain ⟨hule, hupos⟩ := ih (List.cons_ne_nil a rest) (adm6_prefix hadm) (sp_prefix hsp)
        have hnode := lookup_nodeOK6 root hchk (maskOf6 D (a :: rest)) hupos
        have hposw : 0 < score p q ((a :: rest) ++ [b]) := hsp _ [] (by simp) (by simp)
        rw [score_append] at hposw ⊢; rw [maskOf6_snoc]
        cases b with
        | false =>
          rw [show score p q [false] = -(p : Int) by simp [score]] at hposw ⊢
          have hstep := hnode.2.1 (by omega)
          simp only [Bool.toNat_false, Nat.add_zero]; omega
        | true =>
          rw [show score p q [true] = (q : Int) - (p : Int) by simp [score]] at hposw ⊢
          have hstep := hnode.2.2 (ok1K6_of_admissible_append hadm D (Nat.le_refl D))
          simp only [Bool.toNat_true]; omega
  intro w hadm hsp
  cases w with
  | nil => simp [score]
  | cons a rest =>
    obtain ⟨hle, hpos⟩ := hnonempty (a :: rest) (List.cons_ne_nil a rest) hadm hsp
    have hnode := lookup_nodeOK6 root hchk (maskOf6 D (a :: rest)) hpos
    have hM := hnode.1; omega

/-- Periodic lower-bound helper for `k = 6` from a nonnegative-surplus residue pattern. -/
theorem periodic_lower_k6 {D P p q : Nat} {res : List Nat} (hP : 0 < P) (_hp : 0 < q)
    (hnod : res.Nodup) (hlt : ∀ x ∈ res, x < P)
    (hfree : ∀ a : Fin P, ∀ d : Fin D, ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % P ∈ res)
    (hcnt : res.length * q = p * P)
    (hrem : ∀ r : Fin P, p * r.val ≤ q * (periodicWord res P r.val).count true) :
    ∀ n : Nat, ∃ w : List Bool, w.length = n ∧ Admissible 6 D w ∧ p * n ≤ q * w.count true := by
  intro n
  refine ⟨periodicWord res P n, by simp [periodicWord], ?_, ?_⟩
  · intro a d hd hD allIn
    apply hfree ⟨a % P, Nat.mod_lt _ hP⟩ ⟨d - 1, by omega⟩
    intro i
    have hit := (periodic_at.mp (allIn i)).2
    simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit
  · have whole := count_periods hnod hlt (n / P)
    have rem := hrem ⟨n % P, Nat.mod_lt n hP⟩
    change p * (n % P) ≤ q * (periodicWord res P (n % P)).count true at rem
    have append (t r : Nat) : periodicWord res P (t * P + r) =
        periodicWord res P (t * P) ++
        periodicWord res P r := by
      simp [periodicWord, List.range_add, List.map_map,
        Function.comp_def, Nat.add_mod]
    have split : n / P * P + n % P = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n P
    have hq : p * (n / P * P) = q * (n / P * res.length) := by
      calc p * (n / P * P) = n / P * (p * P) := by ac_rfl
        _ = n / P * (res.length * q) := by rw [← hcnt]
        _ = q * (n / P * res.length) := by ac_rfl
    have hbound : p * (n / P * P + n % P) ≤
        q * (periodicWord res P (n / P * P + n % P)).count true := by
      rw [append, List.count_append, whole, Nat.mul_add, Nat.mul_add, hq]; omega
    rwa [split] at hbound

/-! ### 2. Closed Strict-Prefix Potential BSTs for `k = 6, D = 1..6` -/

set_option maxRecDepth 40000 in
/-- Closed `5`-state strict-prefix potential BST for `k = 6, D = 1` (`5/6`, `M = 5`). -/
private def bst6D1 : BST := (.N 7 3 (.N 3 2 (.N 1 1 .E .E) .E) (.N 31 5 (.N 15 4 .E .E) .E))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem check_bst6D1 :
    checkAll 5 6 5 32 (fun m => ok1K6 m 1) bst6D1 bst6D1 = true := by
  decide +kernel

theorem upper_k6_D1 : ∀ w : List Bool, Admissible 6 1 w → 6 * w.count true ≤ 5 * w.length + 5 :=
  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D1 (by decide +kernel) check_bst6D1

set_option maxRecDepth 40000 in
/-- Closed `17`-state strict-prefix potential BST for `k = 6, D = 2` (`4/5`, `M = 6`). -/
private def bst6D2 : BST := (.N 495 5 (.N 31 5 (.N 7 3 (.N 3 2 (.N 1 1 .E .E) .E) (.N 15 4 .E .E)) (.N 125 2 (.N 62 1 .E .E) (.N 251 3 .E .E))) (.N 958 2 (.N 891 3 (.N 759 4 (.N 503 4 .E .E) .E) (.N 957 2 .E .E)) (.N 991 6 (.N 990 1 .E .E) (.N 1007 5 .E .E))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem check_bst6D2 :
    checkAll 4 5 6 1024 (fun m => ok1K6 m 2) bst6D2 bst6D2 = true := by
  decide +kernel

theorem upper_k6_D2 : ∀ w : List Bool, Admissible 6 2 w → 5 * w.count true ≤ 4 * w.length + 6 :=
  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D2 (by decide +kernel) check_bst6D2

set_option maxRecDepth 40000 in
/-- Closed `22`-state strict-prefix potential BST for `k = 6, D = 3` (`4/5`, `M = 6`). -/
private def bst6D3 : BST := (.N 4029 2 (.N 62 1 (.N 7 3 (.N 3 2 (.N 1 1 .E .E) .E) (.N 31 5 (.N 15 4 .E .E) .E)) (.N 503 4 (.N 251 3 (.N 125 2 .E .E) .E) (.N 2014 1 (.N 1007 5 .E .E) .E))) (.N 30653 2 (.N 16119 4 (.N 15855 5 (.N 8059 3 .E .E) .E) (.N 28539 3 (.N 24311 4 .E .E) .E)) (.N 31711 6 (.N 31710 1 (.N 30654 2 .E .E) .E) (.N 32239 5 .E .E))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem check_bst6D3 :
    checkAll 4 5 6 32768 (fun m => ok1K6 m 3) bst6D3 bst6D3 = true := by
  decide +kernel

theorem upper_k6_D3 : ∀ w : List Bool, Admissible 6 3 w → 5 * w.count true ≤ 4 * w.length + 6 :=
  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D3 (by decide +kernel) check_bst6D3

set_option maxRecDepth 40000 in
/-- Closed `27`-state strict-prefix potential BST for `k = 6, D = 4` (`4/5`, `M = 6`). -/
private def bst6D4 : BST := (.N 16119 4 (.N 125 2 (.N 15 4 (.N 3 2 (.N 1 1 .E .E) (.N 7 3 .E .E)) (.N 62 1 (.N 31 5 .E .E) .E)) (.N 2014 1 (.N 503 4 (.N 251 3 .E .E) (.N 1007 5 .E .E)) (.N 8059 3 (.N 4029 2 .E .E) .E))) (.N 777975 4 (.N 257915 3 (.N 64478 1 (.N 32239 5 .E .E) (.N 128957 2 .E .E)) (.N 515831 4 (.N 507375 5 .E .E) .E)) (.N 1014750 1 (.N 980925 2 (.N 913275 3 .E .E) (.N 980926 2 .E .E)) (.N 1031663 5 (.N 1014751 6 .E .E) .E))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem check_bst6D4 :
    checkAll 4 5 6 1048576 (fun m => ok1K6 m 4) bst6D4 bst6D4 = true := by
  decide +kernel

theorem upper_k6_D4 : ∀ w : List Bool, Admissible 6 4 w → 5 * w.count true ≤ 4 * w.length + 6 :=
  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D4 (by decide +kernel) check_bst6D4

set_option maxRecDepth 40000 in
/-- Closed `1343`-state strict-prefix potential BST for `k = 6, D = 5` (`11/15`, `M = 44`). -/
private def bst6D5 : BST := (.N 16235886 6 (.N 1961852 9 (.N 126843 23 (.N 15835 11 (.N 1975 14 (.N 477 6 (.N 62 9 (.N 29 5 (.N 7 12 (.N 3 8 (.N 1 4 .E .E) .E) (.N 15 16 (.N 14 1 .E .E) .E)) (.N 59 9 (.N 31 20 (.N 30 5 .E .E) .E) (.N 61 9 .E .E))) (.N 239 17 (.N 125 13 (.N 123 13 (.N 119 13 .E .E) .E) (.N 238 2 .E .E)) (.N 250 2 (.N 247 17 (.N 246 2 .E .E) .E) (.N 251 17 .E .E)))) (.N 958 10 (.N 501 6 (.N 493 6 (.N 479 21 (.N 478 6 .E .E) .E) (.N 495 21 (.N 494 6 .E .E) .E)) (.N 955 10 (.N 503 21 (.N 502 6 .E .E) .E) (.N 957 10 .E .E))) (.N 1003 10 (.N 990 10 (.N 989 10 (.N 987 10 .E .E) .E) (.N 991 25 .E .E)) (.N 1007 25 (.N 1006 10 (.N 1005 10 .E .E) .E) (.N 1915 14 .E .E))))) (.N 7901 7 (.N 3962 3 (.N 3830 3 (.N 1982 14 (.N 1981 14 (.N 1979 14 .E .E) .E) (.N 2014 14 (.N 2011 14 .E .E) .E)) (.N 3951 18 (.N 3950 3 (.N 3831 18 .E .E) .E) (.N 3958 3 .E .E))) (.N 4028 3 (.N 4022 3 (.N 3964 3 (.N 3963 18 .E .E) .E) (.N 4023 18 .E .E)) (.N 7662 7 (.N 7661 7 (.N 4029 18 .E .E) .E) (.N 7663 22 .E .E)))) (.N 8057 7 (.N 7927 22 (.N 7917 7 (.N 7903 22 (.N 7902 7 .E .E) .E) (.N 7926 7 (.N 7925 7 .E .E) .E)) (.N 8046 7 (.N 8045 7 (.N 7929 7 .E .E) .E) (.N 8047 22 .E .E))) (.N 15326 11 (.N 15323 11 (.N 8059 22 (.N 8058 7 .E .E) .E) (.N 15325 11 .E .E)) (.N 15805 11 (.N 15803 11 (.N 15327 26 .E .E) .E) (.N 15806 11 .E .E)))))) (.N 61308 4 (.N 31671 15 (.N 16117 11 (.N 16091 11 (.N 15854 11 (.N 15853 11 (.N 15851 11 .E .E) .E) (.N 15859 11 (.N 15855 26 .E .E) .E)) (.N 16095 26 (.N 16094 11 (.N 16093 11 .E .E) .E) (.N 16115 11 .E .E))) (.N 30653 15 (.N 30647 15 (.N 16119 26 (.N 16118 11 .E .E) .E) (.N 30651 15 .E .E)) (.N 31611 15 (.N 31607 15 (.N 30654 15 .E .E) .E) (.N 31613 15 .E .E)))) (.N 32231 15 (.N 31719 15 (.N 31709 15 (.N 31707 15 (.N 31703 15 .E .E) .E) (.N 31711 30 (.N 31710 15 .E .E) .E)) (.N 32189 15 (.N 32187 15 (.N 32183 15 .E .E) .E) (.N 32190 15 .E .E))) (.N 61294 4 (.N 32238 15 (.N 32237 15 (.N 32235 15 .E .E) .E) (.N 32239 30 .E .E)) (.N 61306 4 (.N 61302 4 (.N 61295 19 .E .E) .E) (.N 61307 19 .E .E))))) (.N 64462 4 (.N 63419 19 (.N 63406 4 (.N 63223 19 (.N 63222 4 (.N 63214 4 .E .E) .E) (.N 63342 4 (.N 63226 4 .E .E) .E)) (.N 63415 19 (.N 63414 4 (.N 63407 19 .E .E) .E) (.N 63418 4 .E .E))) (.N 64366 4 (.N 63422 19 (.N 63421 19 (.N 63420 4 .E .E) .E) (.N 63438 4 .E .E)) (.N 64378 4 (.N 64375 19 (.N 64374 4 .E .E) .E) (.N 64380 4 .E .E)))) (.N 126446 8 (.N 122590 8 (.N 64474 4 (.N 64471 19 (.N 64470 4 .E .E) .E) (.N 64478 19 (.N 64476 4 .E .E) .E)) (.N 122615 23 (.N 122614 8 (.N 122613 8 .E .E) .E) (.N 126445 8 .E .E))) (.N 126830 8 (.N 126814 8 (.N 126685 8 (.N 126447 23 .E .E) .E) (.N 126829 8 .E .E)) (.N 126841 8 (.N 126838 8 (.N 126831 23 .E .E) .E) (.N 126842 8 .E .E))))))) (.N 980727 20 (.N 490460 1 (.N 253662 12 (.N 128956 8 (.N 128941 8 (.N 128750 8 (.N 126877 8 (.N 126844 8 .E .E) .E) (.N 128925 8 (.N 128757 8 .E .E) .E)) (.N 128949 8 (.N 128943 23 (.N 128942 8 .E .E) .E) (.N 128953 8 .E .E))) (.N 245230 12 (.N 245227 12 (.N 245181 12 (.N 128957 23 .E .E) .E) (.N 245229 12 .E .E)) (.N 253371 12 (.N 252894 12 (.N 245231 27 .E .E) .E) (.N 253629 12 .E .E)))) (.N 257907 12 (.N 257515 12 (.N 253686 12 (.N 253685 12 (.N 253683 12 .E .E) .E) (.N 253755 12 (.N 253687 27 .E .E) .E)) (.N 257886 12 (.N 257883 12 (.N 257851 12 .E .E) .E) (.N 257899 12 .E .E))) (.N 490363 16 (.N 257915 27 (.N 257914 12 (.N 257913 12 .E .E) .E) (.N 490362 1 .E .E)) (.N 490458 1 (.N 490455 16 (.N 490454 1 .E .E) .E) (.N 490459 16 .E .E))))) (.N 507511 16 (.N 507325 16 (.N 506742 1 (.N 490463 31 (.N 490462 16 (.N 490461 16 .E .E) .E) (.N 505789 16 (.N 505788 1 .E .E) .E)) (.N 507259 16 (.N 507258 1 (.N 506743 16 .E .E) .E) (.N 507324 1 .E .E))) (.N 507372 1 (.N 507370 1 (.N 507367 16 (.N 507366 1 .E .E) .E) (.N 507371 16 .E .E)) (.N 507375 31 (.N 507374 16 (.N 507373 16 .E .E) .E) (.N 507510 1 .E .E)))) (.N 515814 1 (.N 515767 16 (.N 515702 1 (.N 515031 16 (.N 515030 1 .E .E) .E) (.N 515766 1 (.N 515703 16 .E .E) .E)) (.N 515798 1 (.N 515773 16 (.N 515772 1 .E .E) .E) (.N 515799 16 .E .E))) (.N 515829 16 (.N 515827 16 (.N 515826 1 (.N 515815 16 .E .E) .E) (.N 515828 1 .E .E)) (.N 980725 5 (.N 515831 31 (.N 515830 16 .E .E) .E) (.N 980726 5 .E .E)))))) (.N 1030062 5 (.N 1014519 20 (.N 980925 20 (.N 980919 20 (.N 980911 20 (.N 980910 5 (.N 980909 5 .E .E) .E) (.N 980918 5 (.N 980917 5 .E .E) .E)) (.N 980923 20 (.N 980922 5 (.N 980921 5 .E .E) .E) (.N 980924 5 .E .E))) (.N 1013485 5 (.N 1011578 5 (.N 1011577 5 (.N 980926 20 .E .E) .E) (.N 1011579 20 .E .E)) (.N 1014517 5 (.N 1013487 20 (.N 1013486 5 .E .E) .E) (.N 1014518 5 .E .E)))) (.N 1014746 5 (.N 1014735 20 (.N 1014651 20 (.N 1014650 5 (.N 1014649 5 .E .E) .E) (.N 1014734 5 (.N 1014733 5 .E .E) .E)) (.N 1014743 20 (.N 1014742 5 (.N 1014741 5 .E .E) .E) (.N 1014745 5 .E .E))) (.N 1014751 35 (.N 1014749 20 (.N 1014748 5 (.N 1014747 20 .E .E) .E) (.N 1014750 20 .E .E)) (.N 1015023 20 (.N 1015022 5 (.N 1015021 5 .E .E) .E) (.N 1030061 5 .E .E))))) (.N 1031658 5 (.N 1031597 5 (.N 1031534 5 (.N 1031406 5 (.N 1031405 5 (.N 1030063 20 .E .E) .E) (.N 1031533 5 (.N 1031407 20 .E .E) .E)) (.N 1031546 5 (.N 1031545 5 (.N 1031535 20 .E .E) .E) (.N 1031547 20 .E .E))) (.N 1031631 20 (.N 1031629 5 (.N 1031599 20 (.N 1031598 5 .E .E) .E) (.N 1031630 5 .E .E)) (.N 1031655 20 (.N 1031654 5 (.N 1031653 5 .E .E) .E) (.N 1031657 5 .E .E)))) (.N 1961822 9 (.N 1961451 9 (.N 1031661 20 (.N 1031660 5 (.N 1031659 20 .E .E) .E) (.N 1031663 35 (.N 1031662 20 .E .E) .E)) (.N 1961455 24 (.N 1961454 9 (.N 1961453 9 .E .E) .E) (.N 1961819 9 .E .E))) (.N 1961843 9 (.N 1961838 9 (.N 1961837 9 (.N 1961835 9 .E .E) .E) (.N 1961839 24 .E .E)) (.N 1961850 9 (.N 1961849 9 (.N 1961846 9 .E .E) .E) (.N 1961851 24 .E .E)))))))) (.N 8117879 17 (.N 4058939 13 (.N 2063070 9 (.N 2029486 9 (.N 2029299 9 (.N 2026974 9 (.N 2023158 9 (.N 2023157 9 (.N 2023155 9 .E .E) .E) (.N 2026971 9 (.N 2023159 24 .E .E) .E)) (.N 2029038 9 (.N 2029037 9 (.N 2029035 9 .E .E) .E) (.N 2029039 24 .E .E))) (.N 2029469 9 (.N 2029303 24 (.N 2029302 9 (.N 2029301 9 .E .E) .E) (.N 2029467 9 .E .E)) (.N 2029483 9 (.N 2029471 24 (.N 2029470 9 .E .E) .E) (.N 2029485 9 .E .E)))) (.N 2029502 24 (.N 2029497 9 (.N 2029493 9 (.N 2029491 9 (.N 2029487 24 .E .E) .E) (.N 2029495 24 (.N 2029494 9 .E .E) .E)) (.N 2029500 9 (.N 2029499 24 (.N 2029498 9 .E .E) .E) (.N 2029501 24 .E .E))) (.N 2060123 9 (.N 2030046 9 (.N 2030045 9 (.N 2030043 9 .E .E) .E) (.N 2030047 24 .E .E)) (.N 2063067 9 (.N 2062814 9 (.N 2060126 9 .E .E) .E) (.N 2063069 9 .E .E))))) (.N 3923687 13 (.N 2063311 24 (.N 2063198 9 (.N 2063093 9 (.N 2063091 9 (.N 2063071 24 .E .E) .E) (.N 2063095 24 (.N 2063094 9 .E .E) .E)) (.N 2063309 9 (.N 2063307 9 (.N 2063262 9 .E .E) .E) (.N 2063310 9 .E .E))) (.N 3922910 13 (.N 2063324 9 (.N 2063322 9 (.N 2063318 9 .E .E) .E) (.N 2063326 24 .E .E)) (.N 3923671 13 (.N 3923645 13 (.N 3923639 13 .E .E) .E) (.N 3923678 13 .E .E)))) (.N 4058075 13 (.N 4046315 13 (.N 3923702 13 (.N 3923701 13 (.N 3923699 13 .E .E) .E) (.N 4046311 13 (.N 3923703 28 .E .E) .E)) (.N 4046319 28 (.N 4046318 13 (.N 4046317 13 .E .E) .E) (.N 4058071 13 .E .E))) (.N 4058603 13 (.N 4058079 28 (.N 4058078 13 (.N 4058077 13 .E .E) .E) (.N 4058599 13 .E .E)) (.N 4058607 28 (.N 4058606 13 (.N 4058605 13 .E .E) .E) (.N 4058935 13 .E .E)))))) (.N 7847278 2 (.N 4126139 13 (.N 4058998 13 (.N 4058987 13 (.N 4058971 13 (.N 4058942 13 (.N 4058941 13 .E .E) .E) (.N 4058983 13 (.N 4058974 13 .E .E) .E)) (.N 4058991 28 (.N 4058990 13 (.N 4058989 13 .E .E) .E) (.N 4058995 13 .E .E))) (.N 4060094 14 (.N 4059003 28 (.N 4059002 13 (.N 4059001 13 .E .E) .E) (.N 4059004 13 .E .E)) (.N 4125629 13 (.N 4120253 13 (.N 4120247 13 .E .E) .E) (.N 4126135 13 .E .E)))) (.N 4126619 13 (.N 4126190 13 (.N 4126183 13 (.N 4126142 13 (.N 4126141 13 .E .E) .E) (.N 4126189 13 (.N 4126187 13 .E .E) .E)) (.N 4126525 13 (.N 4126397 13 (.N 4126191 28 .E .E) .E) (.N 4126615 13 .E .E))) (.N 4126645 13 (.N 4126623 28 (.N 4126622 13 (.N 4126621 13 .E .E) .E) (.N 4126637 13 .E .E)) (.N 4126653 28 (.N 4126652 13 (.N 4126649 13 .E .E) .E) (.N 7845820 2 .E .E))))) (.N 8092630 2 (.N 7847403 17 (.N 7847374 2 (.N 7847342 2 (.N 7847290 2 (.N 7847279 17 .E .E) .E) (.N 7847356 2 (.N 7847343 17 .E .E) .E)) (.N 7847399 17 (.N 7847398 2 (.N 7847375 17 .E .E) .E) (.N 7847402 2 .E .E))) (.N 7851933 6 (.N 7847406 17 (.N 7847405 17 (.N 7847404 2 .E .E) .E) (.N 7847407 32 .E .E)) (.N 8092622 2 (.N 7851935 21 (.N 7851934 6 .E .E) .E) (.N 8092623 17 .E .E)))) (.N 8116154 2 (.N 8114078 6 (.N 8092638 17 (.N 8092636 2 (.N 8092634 2 .E .E) .E) (.N 8114077 6 (.N 8113885 6 .E .E) .E)) (.N 8116143 17 (.N 8116142 2 (.N 8114079 21 .E .E) .E) (.N 8116150 2 .E .E))) (.N 8117210 2 (.N 8117198 2 (.N 8116158 17 (.N 8116156 2 .E .E) .E) (.N 8117206 2 .E .E)) (.N 8117870 2 (.N 8117214 17 (.N 8117212 2 .E .E) .E) (.N 8117878 2 .E .E))))))) (.N 8252382 17 (.N 8190431 25 (.N 8118007 32 (.N 8117980 2 (.N 8117949 17 (.N 8117942 2 (.N 8117884 6 (.N 8117882 2 .E .E) .E) (.N 8117948 2 (.N 8117943 17 .E .E) .E)) (.N 8117975 17 (.N 8117974 2 (.N 8117966 2 .E .E) .E) (.N 8117978 2 .E .E))) (.N 8118002 2 (.N 8117991 17 (.N 8117990 2 (.N 8117982 17 .E .E) .E) (.N 8117996 2 .E .E)) (.N 8118005 17 (.N 8118004 2 (.N 8118003 17 .E .E) .E) (.N 8118006 17 .E .E)))) (.N 8189878 8 (.N 8187807 23 (.N 8120188 3 (.N 8118046 6 (.N 8118008 2 .E .E) .E) (.N 8187806 8 (.N 8187805 8 .E .E) .E)) (.N 8189855 23 (.N 8189854 8 (.N 8189853 8 .E .E) .E) (.N 8189870 8 .E .E))) (.N 8190397 10 (.N 8189886 23 (.N 8189884 8 (.N 8189882 8 .E .E) .E) (.N 8190395 10 .E .E)) (.N 8190429 10 (.N 8190427 10 (.N 8190398 10 .E .E) .E) (.N 8190430 10 .E .E))))) (.N 8245151 23 (.N 8190782 10 (.N 8190453 10 (.N 8190446 10 (.N 8190445 10 (.N 8190443 10 .E .E) .E) (.N 8190451 10 (.N 8190447 25 .E .E) .E)) (.N 8190779 10 (.N 8190455 25 (.N 8190454 10 .E .E) .E) (.N 8190781 10 .E .E))) (.N 8240494 2 (.N 8190878 10 (.N 8190877 10 (.N 8190875 10 .E .E) .E) (.N 8190879 25 .E .E)) (.N 8245149 8 (.N 8240506 2 (.N 8240495 17 .E .E) .E) (.N 8245150 8 .E .E)))) (.N 8252284 2 (.N 8252271 17 (.N 8251258 2 (.N 8245180 8 (.N 8245174 8 .E .E) .E) (.N 8252270 2 (.N 8251259 17 .E .E) .E)) (.N 8252282 2 (.N 8252279 17 (.N 8252278 2 .E .E) .E) (.N 8252283 17 .E .E))) (.N 8252375 17 (.N 8252367 17 (.N 8252366 2 (.N 8252285 17 .E .E) .E) (.N 8252374 2 .E .E)) (.N 8252380 2 (.N 8252379 17 (.N 8252378 2 .E .E) .E) (.N 8252381 17 .E .E)))))) (.N 15694798 6 (.N 8253304 2 (.N 8253243 17 (.N 8253230 2 (.N 8252795 17 (.N 8252794 2 (.N 8252383 32 .E .E) .E) (.N 8253051 17 (.N 8253050 2 .E .E) .E)) (.N 8253239 17 (.N 8253238 2 (.N 8253231 17 .E .E) .E) (.N 8253242 2 .E .E))) (.N 8253275 17 (.N 8253246 17 (.N 8253245 17 (.N 8253244 2 .E .E) .E) (.N 8253274 2 .E .E)) (.N 8253298 2 (.N 8253291 17 (.N 8253290 2 .E .E) .E) (.N 8253299 17 .E .E)))) (.N 15694559 21 (.N 15191967 21 (.N 8253307 32 (.N 8253306 17 (.N 8253305 17 .E .E) .E) (.N 15191966 6 (.N 15191965 6 .E .E) .E)) (.N 15694557 6 (.N 15691641 6 (.N 15191993 6 .E .E) .E) (.N 15694558 6 .E .E))) (.N 15694713 6 (.N 15694686 6 (.N 15694685 6 (.N 15694581 6 .E .E) .E) (.N 15694687 21 .E .E)) (.N 15694751 21 (.N 15694750 6 (.N 15694749 6 .E .E) .E) (.N 15694797 6 .E .E))))) (.N 16185246 6 (.N 15694815 36 (.N 15694810 6 (.N 15694806 6 (.N 15694805 6 (.N 15694799 21 .E .E) .E) (.N 15694809 6 (.N 15694807 21 .E .E) .E)) (.N 15694813 21 (.N 15694812 6 (.N 15694811 21 .E .E) .E) (.N 15694814 21 .E .E))) (.N 15984590 5 (.N 15703870 10 (.N 15703869 10 (.N 15703867 10 .E .E) .E) (.N 15984589 5 .E .E)) (.N 15984604 5 (.N 15984601 5 (.N 15984591 20 .E .E) .E) (.N 16185245 6 .E .E)))) (.N 16232316 6 (.N 16185277 21 (.N 16185269 6 (.N 16185261 6 (.N 16185247 21 .E .E) .E) (.N 16185276 6 (.N 16185273 6 .E .E) .E)) (.N 16232301 6 (.N 16232286 6 (.N 16228158 15 .E .E) .E) (.N 16232313 6 .E .E))) (.N 16235758 6 (.N 16235741 6 (.N 16234428 6 (.N 16234413 6 .E .E) .E) (.N 16235757 6 .E .E)) (.N 16235769 10 (.N 16235765 6 (.N 16235759 21 .E .E) .E) (.N 16235885 6 .E .E))))))))) (.N 30383863 26 (.N 24893358 3 (.N 16506612 6 (.N 16502517 6 (.N 16238526 15 (.N 16236006 6 (.N 16235964 6 (.N 16235949 6 (.N 16235898 6 (.N 16235887 21 .E .E) .E) (.N 16235951 21 (.N 16235950 6 .E .E) .E)) (.N 16235983 21 (.N 16235982 6 (.N 16235981 6 .E .E) .E) (.N 16236005 6 .E .E))) (.N 16236012 6 (.N 16236010 6 (.N 16236009 6 (.N 16236007 21 .E .E) .E) (.N 16236011 21 .E .E)) (.N 16236015 36 (.N 16236014 21 (.N 16236013 21 .E .E) .E) (.N 16236093 10 .E .E)))) (.N 16380894 14 (.N 16379710 12 (.N 16375614 12 (.N 16316366 5 (.N 16240377 7 .E .E) .E) (.N 16379709 12 (.N 16379707 12 .E .E) .E)) (.N 16379772 12 (.N 16379769 12 (.N 16379757 12 .E .E) .E) (.N 16380862 14 .E .E))) (.N 16480989 6 (.N 16381559 14 (.N 16380910 14 (.N 16380903 14 .E .E) .E) (.N 16381758 14 .E .E)) (.N 16481013 6 (.N 16480991 21 (.N 16480990 6 .E .E) .E) (.N 16490302 12 .E .E))))) (.N 16506102 6 (.N 16504750 6 (.N 16504566 6 (.N 16504542 6 (.N 16502519 21 (.N 16502518 6 .E .E) .E) (.N 16504565 6 (.N 16504558 6 .E .E) .E)) (.N 16504734 6 (.N 16504570 6 (.N 16504567 21 .E .E) .E) (.N 16504749 6 .E .E))) (.N 16504766 21 (.N 16504762 6 (.N 16504758 6 (.N 16504751 21 .E .E) .E) (.N 16504764 6 .E .E)) (.N 16505591 21 (.N 16505590 6 (.N 16505589 6 .E .E) .E) (.N 16506101 6 .E .E)))) (.N 16506551 21 (.N 16506487 21 (.N 16506478 6 (.N 16506462 6 (.N 16506103 21 .E .E) .E) (.N 16506486 6 (.N 16506485 6 .E .E) .E)) (.N 16506549 6 (.N 16506492 6 (.N 16506490 6 .E .E) .E) (.N 16506550 6 .E .E))) (.N 16506598 6 (.N 16506583 21 (.N 16506582 6 (.N 16506581 6 .E .E) .E) (.N 16506597 6 .E .E)) (.N 16506610 6 (.N 16506609 6 (.N 16506599 21 .E .E) .E) (.N 16506611 21 .E .E)))))) (.N 20872431 21 (.N 20836156 2 (.N 20834166 2 (.N 18807262 10 (.N 16506615 36 (.N 16506614 21 (.N 16506613 21 .E .E) .E) (.N 18807261 10 (.N 18807259 10 .E .E) .E)) (.N 20703183 17 (.N 20703182 2 (.N 18807263 25 .E .E) .E) (.N 20834158 2 .E .E))) (.N 20834255 17 (.N 20834222 2 (.N 20834172 2 (.N 20834170 2 .E .E) .E) (.N 20834254 2 .E .E)) (.N 20836150 2 (.N 20836142 2 (.N 20835758 2 .E .E) .E) (.N 20836154 2 .E .E)))) (.N 20872155 19 (.N 20872142 4 (.N 20836239 17 (.N 20836238 2 (.N 20836158 17 .E .E) .E) (.N 20871119 19 (.N 20871118 4 .E .E) .E)) (.N 20872151 19 (.N 20872150 4 (.N 20872143 19 .E .E) .E) (.N 20872154 4 .E .E))) (.N 20872413 6 (.N 20872158 19 (.N 20872157 19 (.N 20872156 4 .E .E) .E) (.N 20872159 34 .E .E)) (.N 20872429 6 (.N 20872415 21 (.N 20872414 6 .E .E) .E) (.N 20872430 6 .E .E))))) (.N 24083293 7 (.N 20872654 6 (.N 20872443 21 (.N 20872439 21 (.N 20872438 6 (.N 20872437 6 .E .E) .E) (.N 20872442 6 (.N 20872441 6 .E .E) .E)) (.N 20872607 21 (.N 20872606 6 (.N 20872605 6 .E .E) .E) (.N 20872653 6 .E .E))) (.N 20899798 4 (.N 20899790 4 (.N 20893430 4 (.N 20872655 21 .E .E) .E) (.N 20899791 19 .E .E)) (.N 20899804 4 (.N 20899803 19 (.N 20899802 4 .E .E) .E) (.N 20899806 19 .E .E)))) (.N 24862457 11 (.N 24769511 16 (.N 24373199 17 (.N 24373198 2 (.N 24083417 7 .E .E) .E) (.N 24769510 1 (.N 24373212 2 .E .E) .E)) (.N 24769518 16 (.N 24769516 1 (.N 24769514 1 .E .E) .E) (.N 24835995 11 .E .E))) (.N 24891294 11 (.N 24891291 11 (.N 24891101 11 (.N 24890333 11 .E .E) .E) (.N 24891293 11 .E .E)) (.N 24893174 3 (.N 24893166 3 (.N 24891295 26 .E .E) .E) (.N 24893178 11 .E .E))))))) (.N 29192057 7 (.N 27195294 13 (.N 24967647 22 (.N 24896477 11 (.N 24895196 3 (.N 24895131 11 (.N 24895100 11 (.N 24895038 11 .E .E) .E) (.N 24895164 3 (.N 24895158 3 .E .E) .E)) (.N 24895224 11 (.N 24895220 3 (.N 24895212 3 .E .E) .E) (.N 24896475 11 .E .E))) (.N 24965021 8 (.N 24935398 1 (.N 24896479 26 (.N 24896478 11 .E .E) .E) (.N 24935399 16 .E .E)) (.N 24967645 7 (.N 24965023 23 (.N 24965022 8 .E .E) .E) (.N 24967646 7 .E .E)))) (.N 27194295 13 (.N 24967671 22 (.N 24967663 22 (.N 24967662 7 (.N 24967661 7 .E .E) .E) (.N 24967670 7 (.N 24967669 7 .E .E) .E)) (.N 26180847 21 (.N 26180846 6 (.N 26180845 6 .E .E) .E) (.N 27128807 13 .E .E))) (.N 27194343 13 (.N 27194302 13 (.N 27194301 13 (.N 27194299 13 .E .E) .E) (.N 27194327 13 .E .E)) (.N 27195291 13 (.N 27195287 13 (.N 27195095 13 .E .E) .E) (.N 27195293 13 .E .E))))) (.N 27223931 15 (.N 27213430 2 (.N 27213293 15 (.N 27212775 15 (.N 27195335 13 (.N 27195295 28 .E .E) .E) (.N 27213291 15 (.N 27213287 15 .E .E) .E)) (.N 27213422 2 (.N 27213295 30 (.N 27213294 15 .E .E) .E) (.N 27213423 17 .E .E))) (.N 27213437 17 (.N 27213435 17 (.N 27213434 2 (.N 27213431 17 .E .E) .E) (.N 27213436 2 .E .E)) (.N 27213542 2 (.N 27213519 17 (.N 27213518 2 .E .E) .E) (.N 27213543 17 .E .E)))) (.N 29159278 7 (.N 28818862 3 (.N 27227117 15 (.N 27227115 15 (.N 27227111 15 .E .E) .E) (.N 27227119 30 (.N 27227118 15 .E .E) .E)) (.N 28963822 13 (.N 28963815 13 (.N 28818924 3 .E .E) .E) (.N 29159262 7 .E .E))) (.N 29161973 12 (.N 29159292 7 (.N 29159290 7 (.N 29159286 7 .E .E) .E) (.N 29161971 12 .E .E)) (.N 29191661 7 (.N 29161975 27 (.N 29161974 12 .E .E) .E) (.N 29192045 7 .E .E)))))) (.N 29224793 7 (.N 29223773 7 (.N 29222638 7 (.N 29195213 7 (.N 29194973 7 (.N 29194733 7 (.N 29192060 7 .E .E) .E) (.N 29195117 7 (.N 29194997 7 .E .E) .E)) (.N 29216636 7 (.N 29208444 7 (.N 29195237 7 .E .E) .E) (.N 29222382 7 .E .E))) (.N 29222780 7 (.N 29222774 7 (.N 29222766 7 (.N 29222750 7 .E .E) .E) (.N 29222778 7 .E .E)) (.N 29222862 7 (.N 29222861 7 (.N 29222830 7 .E .E) .E) (.N 29222863 22 .E .E)))) (.N 29224572 7 (.N 29223804 7 (.N 29223799 14 (.N 29223797 7 (.N 29223789 7 .E .E) .E) (.N 29223803 14 (.N 29223801 7 .E .E) .E)) (.N 29224316 7 (.N 29223895 14 (.N 29223805 22 .E .E) .E) (.N 29224541 7 .E .E))) (.N 29224758 7 (.N 29224735 22 (.N 29224734 7 (.N 29224733 7 .E .E) .E) (.N 29224750 7 .E .E)) (.N 29224766 22 (.N 29224764 7 (.N 29224762 7 .E .E) .E) (.N 29224781 7 .E .E))))) (.N 29261050 3 (.N 29225453 7 (.N 29224820 7 (.N 29224798 14 (.N 29224796 7 (.N 29224795 14 .E .E) .E) (.N 29224814 14 (.N 29224812 7 .E .E) .E)) (.N 29224826 14 (.N 29224824 7 (.N 29224822 14 .E .E) .E) (.N 29224828 22 .E .E))) (.N 29259727 19 (.N 29244915 12 (.N 29225455 22 (.N 29225454 7 .E .E) .E) (.N 29259726 4 .E .E)) (.N 29261046 3 (.N 29261039 18 (.N 29261038 3 .E .E) .E) (.N 29261047 18 .E .E)))) (.N 30374763 9 (.N 30374365 9 (.N 29867639 17 (.N 29867638 2 (.N 29261051 18 .E .E) .E) (.N 30374363 9 (.N 30341619 9 .E .E) .E)) (.N 30374379 9 (.N 30374367 24 (.N 30374366 9 .E .E) .E) (.N 30374387 9 .E .E))) (.N 30374883 9 (.N 30374862 9 (.N 30374861 9 (.N 30374859 9 .E .E) .E) (.N 30374863 24 .E .E)) (.N 30383861 11 (.N 30383859 11 (.N 30383603 11 .E .E) .E) (.N 30383862 11 .E .E)))))))) (.N 32370491 10 (.N 31389358 3 (.N 31374582 3 (.N 31259125 9 (.N 30390773 11 (.N 30383987 13 (.N 30383933 13 (.N 30383931 13 (.N 30383927 13 .E .E) .E) (.N 30383975 13 (.N 30383934 13 .E .E) .E)) (.N 30389182 11 (.N 30389181 11 (.N 30389179 11 .E .E) .E) (.N 30390771 11 .E .E))) (.N 31184634 3 (.N 31184622 3 (.N 30390775 26 (.N 30390774 11 .E .E) .E) (.N 31184630 3 .E .E)) (.N 31186678 14 (.N 31186647 14 (.N 31184814 3 .E .E) .E) (.N 31259123 9 .E .E)))) (.N 31356862 18 (.N 31356855 18 (.N 31356846 3 (.N 31259127 24 (.N 31259126 9 .E .E) .E) (.N 31356854 3 (.N 31356847 18 .E .E) .E)) (.N 31356860 3 (.N 31356859 18 (.N 31356858 3 .E .E) .E) (.N 31356861 18 .E .E))) (.N 31373230 3 (.N 31358203 23 (.N 31358202 8 (.N 31358201 8 .E .E) .E) (.N 31373046 3 .E .E)) (.N 31373244 3 (.N 31373242 3 (.N 31373238 3 .E .E) .E) (.N 31373246 18 .E .E))))) (.N 31388590 3 (.N 31383283 10 (.N 31381422 3 (.N 31374774 3 (.N 31374714 3 (.N 31374702 3 .E .E) .E) (.N 31374834 3 (.N 31374822 3 .E .E) .E)) (.N 31381436 3 (.N 31381434 3 (.N 31381430 3 .E .E) .E) (.N 31381438 18 .E .E))) (.N 31385534 18 (.N 31385530 3 (.N 31385526 3 (.N 31385518 3 .E .E) .E) (.N 31385532 3 .E .E)) (.N 31388534 3 (.N 31388407 18 (.N 31388406 3 .E .E) .E) (.N 31388535 18 .E .E)))) (.N 31388646 3 (.N 31388604 3 (.N 31388599 18 (.N 31388598 3 (.N 31388591 18 .E .E) .E) (.N 31388603 18 (.N 31388602 3 .E .E) .E)) (.N 31388630 3 (.N 31388606 18 (.N 31388605 18 .E .E) .E) (.N 31388631 18 .E .E))) (.N 31389115 10 (.N 31389110 3 (.N 31389102 3 (.N 31388647 18 .E .E) .E) (.N 31389114 3 .E .E)) (.N 31389118 18 (.N 31389117 10 (.N 31389116 3 .E .E) .E) (.N 31389163 10 .E .E)))))) (.N 31389628 18 (.N 31389596 3 (.N 31389499 10 (.N 31389374 18 (.N 31389371 10 (.N 31389370 3 (.N 31389366 3 .E .E) .E) (.N 31389373 10 (.N 31389372 3 .E .E) .E)) (.N 31389494 3 (.N 31389486 3 (.N 31389427 10 .E .E) .E) (.N 31389498 3 .E .E))) (.N 31389583 18 (.N 31389502 18 (.N 31389501 10 (.N 31389500 3 .E .E) .E) (.N 31389582 3 .E .E)) (.N 31389594 3 (.N 31389591 18 (.N 31389590 3 .E .E) .E) (.N 31389595 18 .E .E)))) (.N 31389618 3 (.N 31389611 10 (.N 31389599 33 (.N 31389598 18 (.N 31389597 18 .E .E) .E) (.N 31389610 3 (.N 31389606 3 .E .E) .E)) (.N 31389614 18 (.N 31389613 10 (.N 31389612 3 .E .E) .E) (.N 31389615 25 .E .E))) (.N 31389623 25 (.N 31389621 10 (.N 31389620 3 (.N 31389619 10 .E .E) .E) (.N 31389622 18 .E .E)) (.N 31389626 18 (.N 31389625 10 (.N 31389624 3 .E .E) .E) (.N 31389627 25 .E .E))))) (.N 31964657 5 (.N 31948025 5 (.N 31407079 15 (.N 31389942 3 (.N 31389630 33 (.N 31389629 25 .E .E) .E) (.N 31399673 8 (.N 31389943 18 .E .E) .E)) (.N 31407741 14 (.N 31407739 14 (.N 31407735 14 .E .E) .E) (.N 31711035 13 .E .E))) (.N 31964409 5 (.N 31964399 20 (.N 31964398 5 (.N 31964397 5 .E .E) .E) (.N 31964405 5 .E .E)) (.N 31964646 5 (.N 31964645 5 (.N 31964597 5 .E .E) .E) (.N 31964647 20 .E .E)))) (.N 31971805 7 (.N 31969181 9 (.N 31969146 7 (.N 31969145 7 (.N 31969017 7 .E .E) .E) (.N 31969179 9 (.N 31969147 22 .E .E) .E)) (.N 31969203 9 (.N 31969183 24 (.N 31969182 9 .E .E) .E) (.N 31969209 9 .E .E))) (.N 31972603 22 (.N 31972601 7 (.N 31971807 22 (.N 31971806 7 .E .E) .E) (.N 31972602 7 .E .E)) (.N 32369533 14 (.N 32369531 14 (.N 32369527 14 .E .E) .E) (.N 32369623 14 .E .E))))))) (.N 32472031 44 (.N 32469983 29 (.N 32463835 14 (.N 32406779 20 (.N 32370553 10 (.N 32370523 10 (.N 32370494 10 (.N 32370493 10 .E .E) .E) (.N 32370547 10 (.N 32370539 10 .E .E) .E)) (.N 32406777 5 (.N 32370555 25 (.N 32370554 10 .E .E) .E) (.N 32406778 5 .E .E))) (.N 32455647 29 (.N 32455645 14 (.N 32455643 14 (.N 32455639 14 .E .E) .E) (.N 32455646 14 .E .E)) (.N 32463739 14 (.N 32456317 19 (.N 32456316 4 .E .E) .E) (.N 32463831 14 .E .E)))) (.N 32467931 14 (.N 32464573 14 (.N 32463839 29 (.N 32463838 14 (.N 32463837 14 .E .E) .E) (.N 32464567 14 (.N 32464507 14 .E .E) .E)) (.N 32464633 14 (.N 32464627 14 (.N 32464603 14 .E .E) .E) (.N 32467927 14 .E .E))) (.N 32468857 10 (.N 32467935 29 (.N 32467934 14 (.N 32467933 14 .E .E) .E) (.N 32468827 10 .E .E)) (.N 32469981 14 (.N 32469979 14 (.N 32469975 14 .E .E) .E) (.N 32469982 14 .E .E))))) (.N 32471929 10 (.N 32471771 14 (.N 32471518 14 (.N 32471511 14 (.N 32471483 14 (.N 32471419 14 .E .E) .E) (.N 32471517 14 (.N 32471515 14 .E .E) .E)) (.N 32471539 14 (.N 32471531 14 (.N 32471519 29 .E .E) .E) (.N 32471767 14 .E .E))) (.N 32471895 14 (.N 32471775 29 (.N 32471774 14 (.N 32471773 14 .E .E) .E) (.N 32471797 10 .E .E)) (.N 32471902 14 (.N 32471901 14 (.N 32471899 14 .E .E) .E) (.N 32471903 29 .E .E)))) (.N 32472019 14 (.N 32472007 14 (.N 32471965 14 (.N 32471963 14 (.N 32471959 14 .E .E) .E) (.N 32471967 29 (.N 32471966 14 .E .E) .E)) (.N 32472014 14 (.N 32472013 14 (.N 32472011 14 .E .E) .E) (.N 32472015 29 .E .E))) (.N 32472026 14 (.N 32472023 29 (.N 32472022 14 (.N 32472021 14 .E .E) .E) (.N 32472025 14 .E .E)) (.N 32472029 29 (.N 32472028 14 (.N 32472027 29 .E .E) .E) (.N 32472030 29 .E .E)))))) (.N 33009517 10 (.N 32763119 18 (.N 32759538 1 (.N 32759414 1 (.N 32480755 11 (.N 32477052 4 (.N 32472187 14 .E .E) .E) (.N 32751228 1 (.N 32632733 9 .E .E) .E)) (.N 32759420 1 (.N 32759418 1 (.N 32759415 16 .E .E) .E) (.N 32759514 1 .E .E))) (.N 32761789 18 (.N 32761724 3 (.N 32759544 1 (.N 32759539 16 .E .E) .E) (.N 32761788 3 .E .E)) (.N 32761820 3 (.N 32761807 18 (.N 32761806 3 .E .E) .E) (.N 32763118 3 .E .E)))) (.N 33005038 10 (.N 32962027 10 (.N 32961979 10 (.N 32763517 18 (.N 32763516 3 .E .E) .E) (.N 32961982 10 (.N 32961981 10 .E .E) .E)) (.N 33005035 10 (.N 32980605 16 (.N 32980604 1 .E .E) .E) (.N 33005037 10 .E .E))) (.N 33009134 10 (.N 33009131 10 (.N 33009085 10 (.N 33005039 25 .E .E) .E) (.N 33009133 10 .E .E)) (.N 33009499 10 (.N 33009469 10 (.N 33009135 25 .E .E) .E) (.N 33009502 10 .E .E))))) (.N 33013102 10 (.N 33012925 10 (.N 33011183 25 (.N 33011179 10 (.N 33009532 10 (.N 33009529 10 .E .E) .E) (.N 33011182 10 (.N 33011181 10 .E .E) .E)) (.N 33012206 10 (.N 33012205 10 (.N 33012203 10 .E .E) .E) (.N 33012207 25 .E .E))) (.N 33012975 25 (.N 33012973 10 (.N 33012971 10 (.N 33012957 10 .E .E) .E) (.N 33012974 10 .E .E)) (.N 33013099 10 (.N 33012985 10 (.N 33012981 10 .E .E) .E) (.N 33013101 10 .E .E)))) (.N 33013221 10 (.N 33013195 10 (.N 33013165 10 (.N 33013163 10 (.N 33013103 25 .E .E) .E) (.N 33013167 25 (.N 33013166 10 .E .E) .E)) (.N 33013199 25 (.N 33013198 10 (.N 33013197 10 .E .E) .E) (.N 33013219 10 .E .E))) (.N 33013227 25 (.N 33013225 10 (.N 33013223 25 (.N 33013222 10 .E .E) .E) (.N 33013226 10 .E .E)) (.N 33013230 25 (.N 33013229 25 (.N 33013228 10 .E .E) .E) (.N 33013231 40 .E .E))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem check_bst6D5 :
    checkAll 11 15 44 33554432 (fun m => ok1K6 m 5) bst6D5 bst6D5 = true := by
  decide +kernel

theorem upper_k6_D5 : ∀ w : List Bool, Admissible 6 5 w → 15 * w.count true ≤ 11 * w.length + 44 :=
  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D5 (by decide +kernel) check_bst6D5

set_option maxRecDepth 40000 in
/-- Closed `3424`-state strict-prefix potential BST for `k = 6, D = 6` (`5/7`, `M = 24`). -/
private def bst6D6 : BST := (.N 32472014 8 (.N 4057981 9 (.N 507321 3 (.N 63413 4 (.N 15335 7 (.N 2011 8 (.N 501 4 (.N 125 7 (.N 30 3 (.N 14 1 (.N 3 4 (.N 1 2 .E .E) (.N 7 6 .E .E)) (.N 29 3 (.N 15 8 .E .E) .E)) (.N 62 5 (.N 59 5 (.N 31 10 .E .E) (.N 61 5 .E .E)) (.N 123 7 (.N 119 7 .E .E) .E))) (.N 477 4 (.N 247 9 (.N 239 9 (.N 238 2 .E .E) (.N 246 2 .E .E)) (.N 251 9 (.N 250 2 .E .E) .E)) (.N 493 4 (.N 479 11 (.N 478 4 .E .E) .E) (.N 495 11 (.N 494 4 .E .E) .E)))) (.N 1910 1 (.N 989 6 (.N 957 6 (.N 503 11 (.N 502 4 .E .E) (.N 955 6 .E .E)) (.N 987 6 (.N 958 6 .E .E) .E)) (.N 1005 6 (.N 991 13 (.N 990 6 .E .E) (.N 1003 6 .E .E)) (.N 1007 13 (.N 1006 6 .E .E) .E))) (.N 1979 8 (.N 1974 1 (.N 1915 8 (.N 1914 1 .E .E) (.N 1916 1 .E .E)) (.N 1978 1 (.N 1975 8 .E .E) .E)) (.N 1982 8 (.N 1981 8 (.N 1980 1 .E .E) .E) (.N 2010 1 (.N 2006 1 .E .E) .E))))) (.N 7663 12 (.N 3963 10 (.N 3833 3 (.N 3829 3 (.N 2014 8 (.N 2012 1 .E .E) (.N 3821 3 .E .E)) (.N 3831 10 (.N 3830 3 .E .E) .E)) (.N 3958 3 (.N 3950 3 (.N 3949 3 .E .E) (.N 3951 10 .E .E)) (.N 3962 3 (.N 3961 3 .E .E) .E))) (.N 4028 3 (.N 4022 3 (.N 4013 3 (.N 3964 3 .E .E) (.N 4021 3 .E .E)) (.N 4025 3 (.N 4023 10 .E .E) .E)) (.N 7659 5 (.N 7643 5 (.N 4029 10 .E .E) .E) (.N 7662 5 (.N 7661 5 .E .E) .E)))) (.N 8045 5 (.N 7923 5 (.N 7902 5 (.N 7899 5 (.N 7667 5 .E .E) (.N 7901 5 .E .E)) (.N 7917 5 (.N 7903 12 .E .E) .E)) (.N 7929 5 (.N 7926 5 (.N 7925 5 .E .E) (.N 7927 12 .E .E)) (.N 8043 5 (.N 8027 5 .E .E) .E))) (.N 15287 7 (.N 8057 5 (.N 8047 12 (.N 8046 5 .E .E) (.N 8051 5 .E .E)) (.N 8059 12 (.N 8058 5 .E .E) .E)) (.N 15325 7 (.N 15323 7 (.N 15319 7 .E .E) .E) (.N 15327 14 (.N 15326 7 .E .E) .E)))))) (.N 31710 9 (.N 30646 2 (.N 16091 7 (.N 15851 7 (.N 15806 7 (.N 15803 7 (.N 15799 7 .E .E) (.N 15805 7 .E .E)) (.N 15847 7 (.N 15835 7 .E .E) .E)) (.N 15859 7 (.N 15854 7 (.N 15853 7 .E .E) (.N 15855 14 .E .E)) (.N 16087 7 (.N 16055 7 .E .E) .E))) (.N 16118 7 (.N 16103 7 (.N 16094 7 (.N 16093 7 .E .E) (.N 16095 14 .E .E)) (.N 16117 7 (.N 16115 7 .E .E) .E)) (.N 30575 9 (.N 30574 2 (.N 16119 14 .E .E) .E) (.N 30639 9 (.N 30638 2 .E .E) .E)))) (.N 31611 9 (.N 30670 2 (.N 30652 2 (.N 30650 2 (.N 30647 9 .E .E) (.N 30651 9 .E .E)) (.N 30654 9 (.N 30653 9 .E .E) .E)) (.N 31606 2 (.N 31598 2 (.N 30671 9 .E .E) (.N 31599 9 .E .E)) (.N 31610 2 (.N 31607 9 .E .E) .E))) (.N 31702 2 (.N 31671 9 (.N 31613 9 (.N 31612 2 .E .E) (.N 31670 2 .E .E)) (.N 31695 9 (.N 31694 2 .E .E) .E)) (.N 31707 9 (.N 31706 2 (.N 31703 9 .E .E) .E) (.N 31709 9 (.N 31708 2 .E .E) .E))))) (.N 61151 11 (.N 32190 9 (.N 32175 9 (.N 32110 2 (.N 31718 2 (.N 31711 16 .E .E) (.N 31719 9 .E .E)) (.N 32174 2 (.N 32111 9 .E .E) .E)) (.N 32187 9 (.N 32183 9 (.N 32182 2 .E .E) (.N 32186 2 .E .E)) (.N 32189 9 (.N 32188 2 .E .E) .E))) (.N 32236 2 (.N 32231 9 (.N 32207 9 (.N 32206 2 .E .E) (.N 32230 2 .E .E)) (.N 32235 9 (.N 32234 2 .E .E) .E)) (.N 32239 16 (.N 32238 9 (.N 32237 9 .E .E) .E) (.N 61150 4 (.N 61149 4 .E .E) .E)))) (.N 63198 4 (.N 61306 4 (.N 61295 11 (.N 61293 4 (.N 61278 4 .E .E) (.N 61294 4 .E .E)) (.N 61305 4 (.N 61302 4 .E .E) .E)) (.N 61341 4 (.N 61308 4 (.N 61307 11 .E .E) .E) (.N 61343 11 (.N 61342 4 .E .E) .E))) (.N 63389 4 (.N 63223 11 (.N 63221 4 (.N 63214 4 .E .E) (.N 63222 4 .E .E)) (.N 63342 4 (.N 63226 4 .E .E) .E)) (.N 63405 4 (.N 63391 11 (.N 63390 4 .E .E) .E) (.N 63407 11 (.N 63406 4 .E .E) .E))))))) (.N 253559 8 (.N 126831 13 (.N 64478 11 (.N 64374 4 (.N 63421 11 (.N 63418 4 (.N 63415 11 (.N 63414 4 .E .E) (.N 63417 4 .E .E)) (.N 63420 4 (.N 63419 11 .E .E) .E)) (.N 64350 4 (.N 63438 4 (.N 63422 11 .E .E) (.N 64222 4 .E .E)) (.N 64373 4 (.N 64366 4 .E .E) .E))) (.N 64462 4 (.N 64413 4 (.N 64378 4 (.N 64375 11 .E .E) (.N 64380 4 .E .E)) (.N 64415 11 (.N 64414 4 .E .E) .E)) (.N 64471 11 (.N 64470 4 (.N 64469 4 .E .E) .E) (.N 64476 4 (.N 64474 4 .E .E) .E)))) (.N 126443 6 (.N 122613 6 (.N 122557 6 (.N 122301 6 (.N 122299 6 .E .E) (.N 122302 6 .E .E)) (.N 122611 6 (.N 122590 6 .E .E) .E)) (.N 122685 6 (.N 122615 13 (.N 122614 6 .E .E) (.N 122683 6 .E .E)) (.N 126397 6 (.N 122686 6 .E .E) .E))) (.N 126782 6 (.N 126685 6 (.N 126446 6 (.N 126445 6 .E .E) (.N 126447 13 .E .E)) (.N 126781 6 (.N 126779 6 .E .E) .E)) (.N 126827 6 (.N 126814 6 (.N 126811 6 .E .E) .E) (.N 126830 6 (.N 126829 6 .E .E) .E))))) (.N 244604 1 (.N 128830 6 (.N 126877 6 (.N 126842 6 (.N 126838 6 (.N 126835 6 .E .E) (.N 126841 6 .E .E)) (.N 126844 6 (.N 126843 13 .E .E) .E)) (.N 128757 6 (.N 128701 6 (.N 128445 6 .E .E) (.N 128750 6 .E .E)) (.N 128829 6 (.N 128827 6 .E .E) .E))) (.N 128953 6 (.N 128942 6 (.N 128939 6 (.N 128925 6 .E .E) (.N 128941 6 .E .E)) (.N 128949 6 (.N 128943 13 .E .E) .E)) (.N 244598 1 (.N 128957 13 (.N 128956 6 .E .E) .E) (.N 244602 1 (.N 244599 8 .E .E) .E)))) (.N 245366 1 (.N 245226 1 (.N 245181 8 (.N 245115 8 (.N 245114 1 .E .E) (.N 245180 1 .E .E)) (.N 245223 8 (.N 245222 1 .E .E) .E)) (.N 245229 8 (.N 245228 1 (.N 245227 8 .E .E) .E) (.N 245231 15 (.N 245230 8 .E .E) .E))) (.N 252890 1 (.N 252794 1 (.N 245370 1 (.N 245367 8 .E .E) (.N 245372 1 .E .E)) (.N 252887 8 (.N 252886 1 .E .E) .E)) (.N 253370 1 (.N 252894 8 (.N 252892 1 .E .E) .E) (.N 253558 1 (.N 253371 8 .E .E) .E)))))) (.N 489199 10 (.N 257403 8 (.N 253676 1 (.N 253654 1 (.N 253623 8 (.N 253564 1 (.N 253562 1 .E .E) (.N 253622 1 .E .E)) (.N 253629 8 (.N 253628 1 .E .E) .E)) (.N 253662 8 (.N 253658 1 (.N 253655 8 .E .E) (.N 253660 1 .E .E)) (.N 253671 8 (.N 253670 1 .E .E) .E))) (.N 253688 1 (.N 253685 8 (.N 253683 8 (.N 253682 1 .E .E) (.N 253684 1 .E .E)) (.N 253687 15 (.N 253686 8 .E .E) .E)) (.N 256890 1 (.N 253755 8 (.N 253754 1 .E .E) .E) (.N 257402 1 (.N 256891 8 .E .E) .E)))) (.N 257883 8 (.N 257659 8 (.N 257654 1 (.N 257514 1 (.N 257500 1 .E .E) (.N 257515 8 .E .E)) (.N 257658 1 (.N 257655 8 .E .E) .E)) (.N 257851 8 (.N 257661 8 (.N 257660 1 .E .E) (.N 257850 1 .E .E)) (.N 257882 1 (.N 257878 1 .E .E) .E))) (.N 257912 1 (.N 257899 8 (.N 257886 8 (.N 257884 1 .E .E) (.N 257898 1 .E .E)) (.N 257907 8 (.N 257906 1 .E .E) .E)) (.N 257915 15 (.N 257914 8 (.N 257913 8 .E .E) .E) (.N 489198 3 (.N 489197 3 .E .E) .E))))) (.N 505589 3 (.N 490455 10 (.N 490362 3 (.N 490230 3 (.N 489209 3 (.N 489205 3 .E .E) (.N 490229 3 .E .E)) (.N 490361 3 (.N 490231 10 .E .E) .E)) (.N 490447 10 (.N 490445 3 (.N 490363 10 .E .E) (.N 490446 3 .E .E)) (.N 490454 3 (.N 490453 3 .E .E) .E))) (.N 490463 17 (.N 490460 3 (.N 490458 3 (.N 490457 3 .E .E) (.N 490459 10 .E .E)) (.N 490462 10 (.N 490461 10 .E .E) .E)) (.N 490735 10 (.N 490734 3 (.N 490733 3 .E .E) .E) (.N 490745 3 (.N 490741 3 .E .E) .E)))) (.N 507119 10 (.N 505789 10 (.N 505781 3 (.N 505774 3 (.N 505773 3 .E .E) (.N 505775 10 .E .E)) (.N 505788 3 (.N 505785 3 .E .E) .E)) (.N 506743 10 (.N 506742 3 (.N 506741 3 .E .E) .E) (.N 507118 3 (.N 507117 3 .E .E) .E))) (.N 507258 3 (.N 507246 3 (.N 507129 3 (.N 507125 3 .E .E) (.N 507245 3 .E .E)) (.N 507257 3 (.N 507247 10 .E .E) .E)) (.N 507310 3 (.N 507309 3 (.N 507259 10 .E .E) .E) (.N 507317 3 (.N 507311 10 .E .E) .E)))))))) (.N 1031662 12 (.N 1013483 5 (.N 515814 3 (.N 515001 3 (.N 507373 10 (.N 507365 3 (.N 507342 3 (.N 507325 10 (.N 507324 3 .E .E) (.N 507341 3 .E .E)) (.N 507353 3 (.N 507343 10 .E .E) .E)) (.N 507370 3 (.N 507367 10 (.N 507366 3 .E .E) (.N 507369 3 .E .E)) (.N 507372 3 (.N 507371 10 .E .E) .E))) (.N 513781 3 (.N 507509 3 (.N 507375 17 (.N 507374 10 .E .E) (.N 507377 3 .E .E)) (.N 507511 10 (.N 507510 3 .E .E) .E)) (.N 514805 3 (.N 513783 10 (.N 513782 3 .E .E) .E) (.N 514807 10 (.N 514806 3 .E .E) .E)))) (.N 515702 3 (.N 515317 3 (.N 515309 3 (.N 515030 3 (.N 515029 3 .E .E) (.N 515031 10 .E .E)) (.N 515311 10 (.N 515310 3 .E .E) .E)) (.N 515322 3 (.N 515319 10 (.N 515318 3 .E .E) (.N 515321 3 .E .E)) (.N 515701 3 (.N 515323 10 .E .E) .E))) (.N 515772 3 (.N 515766 3 (.N 515757 3 (.N 515703 10 .E .E) (.N 515765 3 .E .E)) (.N 515769 3 (.N 515767 10 .E .E) .E)) (.N 515798 3 (.N 515797 3 (.N 515773 10 .E .E) .E) (.N 515813 3 (.N 515799 10 .E .E) .E))))) (.N 980910 5 (.N 980461 5 (.N 515830 10 (.N 515827 10 (.N 515825 3 (.N 515815 10 .E .E) (.N 515826 3 .E .E)) (.N 515829 10 (.N 515828 3 .E .E) .E)) (.N 978411 5 (.N 978395 5 (.N 515831 17 .E .E) (.N 978398 5 .E .E)) (.N 980459 5 (.N 978419 5 .E .E) .E))) (.N 980891 5 (.N 980725 5 (.N 980463 12 (.N 980462 5 .E .E) (.N 980723 5 .E .E)) (.N 980727 12 (.N 980726 5 .E .E) .E)) (.N 980895 12 (.N 980894 5 (.N 980893 5 .E .E) .E) (.N 980909 5 (.N 980907 5 .E .E) .E)))) (.N 981469 5 (.N 980922 5 (.N 980918 5 (.N 980915 5 (.N 980911 12 .E .E) (.N 980917 5 .E .E)) (.N 980921 5 (.N 980919 12 .E .E) .E)) (.N 980925 12 (.N 980924 5 (.N 980923 12 .E .E) .E) (.N 981467 5 (.N 980926 12 .E .E) .E))) (.N 1011550 5 (.N 981491 5 (.N 981471 12 (.N 981470 5 .E .E) (.N 981483 5 .E .E)) (.N 1011547 5 (.N 1011179 5 .E .E) .E)) (.N 1011577 5 (.N 1011571 5 (.N 1011563 5 .E .E) .E) (.N 1011579 12 (.N 1011578 5 .E .E) .E)))))) (.N 1027566 5 (.N 1014683 5 (.N 1014515 5 (.N 1014239 12 (.N 1014235 5 (.N 1013486 5 (.N 1013485 5 .E .E) (.N 1013487 12 .E .E)) (.N 1014238 5 (.N 1014237 5 .E .E) .E)) (.N 1014493 5 (.N 1014259 5 (.N 1014251 5 .E .E) (.N 1014491 5 .E .E)) (.N 1014495 12 (.N 1014494 5 .E .E) .E))) (.N 1014623 12 (.N 1014619 5 (.N 1014518 5 (.N 1014517 5 .E .E) (.N 1014519 12 .E .E)) (.N 1014622 5 (.N 1014621 5 .E .E) .E)) (.N 1014649 5 (.N 1014643 5 (.N 1014635 5 .E .E) .E) (.N 1014651 12 (.N 1014650 5 .E .E) .E)))) (.N 1014746 5 (.N 1014734 5 (.N 1014707 5 (.N 1014686 5 (.N 1014685 5 .E .E) (.N 1014687 12 .E .E)) (.N 1014733 5 (.N 1014731 5 .E .E) .E)) (.N 1014742 5 (.N 1014739 5 (.N 1014735 12 .E .E) (.N 1014741 5 .E .E)) (.N 1014745 5 (.N 1014743 12 .E .E) .E))) (.N 1015019 5 (.N 1014750 12 (.N 1014748 5 (.N 1014747 12 .E .E) (.N 1014749 12 .E .E)) (.N 1014755 5 (.N 1014751 19 .E .E) .E)) (.N 1015023 12 (.N 1015022 5 (.N 1015021 5 .E .E) .E) (.N 1027565 5 (.N 1027563 5 .E .E) .E))))) (.N 1031515 5 (.N 1030623 12 (.N 1030059 5 (.N 1029614 5 (.N 1029611 5 (.N 1027567 12 .E .E) (.N 1029613 5 .E .E)) (.N 1030003 5 (.N 1029615 12 .E .E) .E)) (.N 1030619 5 (.N 1030062 5 (.N 1030061 5 .E .E) (.N 1030063 12 .E .E)) (.N 1030622 5 (.N 1030621 5 .E .E) .E))) (.N 1030646 5 (.N 1030639 12 (.N 1030637 5 (.N 1030635 5 .E .E) (.N 1030638 5 .E .E)) (.N 1030645 5 (.N 1030643 5 .E .E) .E)) (.N 1031405 5 (.N 1031403 5 (.N 1030647 12 .E .E) .E) (.N 1031407 12 (.N 1031406 5 .E .E) .E)))) (.N 1031627 5 (.N 1031546 5 (.N 1031535 12 (.N 1031533 5 (.N 1031531 5 .E .E) (.N 1031534 5 .E .E)) (.N 1031545 5 (.N 1031539 5 .E .E) .E)) (.N 1031597 5 (.N 1031595 5 (.N 1031547 12 .E .E) .E) (.N 1031599 12 (.N 1031598 5 .E .E) .E))) (.N 1031655 12 (.N 1031651 5 (.N 1031630 5 (.N 1031629 5 .E .E) (.N 1031631 12 .E .E)) (.N 1031654 5 (.N 1031653 5 .E .E) .E)) (.N 1031659 12 (.N 1031658 5 (.N 1031657 5 .E .E) .E) (.N 1031661 12 (.N 1031660 5 .E .E) .E))))))) (.N 2060126 7 (.N 2029035 7 (.N 1961850 7 (.N 1961787 7 (.N 1960927 14 (.N 1960923 7 (.N 1956839 7 (.N 1031663 19 .E .E) (.N 1960919 7 .E .E)) (.N 1960926 7 (.N 1960925 7 .E .E) .E)) (.N 1961454 7 (.N 1961451 7 (.N 1961447 7 .E .E) (.N 1961453 7 .E .E)) (.N 1961783 7 (.N 1961455 14 .E .E) .E))) (.N 1961837 7 (.N 1961822 7 (.N 1961790 7 (.N 1961789 7 .E .E) (.N 1961819 7 .E .E)) (.N 1961835 7 (.N 1961831 7 .E .E) .E)) (.N 1961843 7 (.N 1961839 14 (.N 1961838 7 .E .E) .E) (.N 1961849 7 (.N 1961846 7 .E .E) .E)))) (.N 2026971 7 (.N 2023101 7 (.N 1962983 7 (.N 1961852 7 (.N 1961851 14 .E .E) (.N 1962942 7 .E .E)) (.N 2023095 7 (.N 2022359 7 .E .E) .E)) (.N 2023157 7 (.N 2023143 7 (.N 2023127 7 .E .E) (.N 2023155 7 .E .E)) (.N 2023159 14 (.N 2023158 7 .E .E) .E))) (.N 2028519 7 (.N 2028477 7 (.N 2028471 7 (.N 2026974 7 .E .E) (.N 2028475 7 .E .E)) (.N 2028503 7 (.N 2028478 7 .E .E) .E)) (.N 2028989 7 (.N 2028987 7 (.N 2028983 7 .E .E) .E) (.N 2029031 7 (.N 2028990 7 .E .E) .E))))) (.N 2029486 7 (.N 2029367 7 (.N 2029246 7 (.N 2029239 7 (.N 2029038 7 (.N 2029037 7 .E .E) (.N 2029039 14 .E .E)) (.N 2029245 7 (.N 2029243 7 .E .E) .E)) (.N 2029301 7 (.N 2029287 7 (.N 2029271 7 .E .E) (.N 2029299 7 .E .E)) (.N 2029303 14 (.N 2029302 7 .E .E) .E))) (.N 2029469 7 (.N 2029415 7 (.N 2029373 7 (.N 2029371 7 .E .E) (.N 2029374 7 .E .E)) (.N 2029467 7 (.N 2029463 7 .E .E) .E)) (.N 2029479 7 (.N 2029471 14 (.N 2029470 7 .E .E) .E) (.N 2029485 7 (.N 2029483 7 .E .E) .E)))) (.N 2030039 7 (.N 2029498 7 (.N 2029494 7 (.N 2029491 7 (.N 2029487 14 .E .E) (.N 2029493 7 .E .E)) (.N 2029497 7 (.N 2029495 14 .E .E) .E)) (.N 2029501 14 (.N 2029500 7 (.N 2029499 14 .E .E) .E) (.N 2029511 7 (.N 2029502 14 .E .E) .E))) (.N 2059227 7 (.N 2030047 14 (.N 2030045 7 (.N 2030043 7 .E .E) (.N 2030046 7 .E .E)) (.N 2059223 7 (.N 2055134 7 .E .E) .E)) (.N 2059231 14 (.N 2059230 7 (.N 2059229 7 .E .E) .E) (.N 2060123 7 (.N 2060007 7 .E .E) .E)))))) (.N 3923671 9 (.N 2063318 7 (.N 2063071 14 (.N 2061295 14 (.N 2061291 7 (.N 2061278 7 (.N 2061246 7 .E .E) (.N 2061287 7 .E .E)) (.N 2061294 7 (.N 2061293 7 .E .E) .E)) (.N 2063067 7 (.N 2063031 7 (.N 2062814 7 .E .E) (.N 2063063 7 .E .E)) (.N 2063070 7 (.N 2063069 7 .E .E) .E))) (.N 2063262 7 (.N 2063094 7 (.N 2063091 7 (.N 2063079 7 .E .E) (.N 2063093 7 .E .E)) (.N 2063198 7 (.N 2063095 14 .E .E) .E)) (.N 2063309 7 (.N 2063307 7 (.N 2063303 7 .E .E) .E) (.N 2063311 14 (.N 2063310 7 .E .E) .E)))) (.N 3922908 2 (.N 3921846 2 (.N 3913678 2 (.N 2063324 7 (.N 2063322 7 .E .E) (.N 2063326 14 .E .E)) (.N 3921839 9 (.N 3921838 2 .E .E) .E)) (.N 3922894 2 (.N 3921852 2 (.N 3921850 2 .E .E) (.N 3921854 9 .E .E)) (.N 3922906 2 (.N 3922902 2 .E .E) .E))) (.N 3923638 2 (.N 3923575 9 (.N 3923566 2 (.N 3922910 9 .E .E) (.N 3923574 2 .E .E)) (.N 3923580 2 (.N 3923578 2 .E .E) .E)) (.N 3923645 9 (.N 3923644 2 (.N 3923639 9 .E .E) .E) (.N 3923670 2 (.N 3923662 2 .E .E) .E))))) (.N 4046311 9 (.N 3925884 2 (.N 3923698 2 (.N 3923686 2 (.N 3923676 2 (.N 3923674 2 .E .E) (.N 3923678 9 .E .E)) (.N 3923692 2 (.N 3923687 9 .E .E) .E)) (.N 3923702 9 (.N 3923700 2 (.N 3923699 9 .E .E) (.N 3923701 9 .E .E)) (.N 3923704 2 (.N 3923703 16 .E .E) .E))) (.N 4046202 2 (.N 4044719 9 (.N 3925967 9 (.N 3925966 2 .E .E) (.N 4044718 2 .E .E)) (.N 4046191 9 (.N 4046190 2 .E .E) .E)) (.N 4046286 2 (.N 4046255 9 (.N 4046254 2 .E .E) .E) (.N 4046310 2 (.N 4046287 9 .E .E) .E)))) (.N 4056955 9 (.N 4053942 2 (.N 4046317 9 (.N 4046315 9 (.N 4046314 2 .E .E) (.N 4046316 2 .E .E)) (.N 4046319 16 (.N 4046318 9 .E .E) .E)) (.N 4056943 9 (.N 4056942 2 (.N 4053948 2 .E .E) .E) (.N 4056954 2 (.N 4056950 2 .E .E) .E))) (.N 4057967 9 (.N 4057038 2 (.N 4057006 2 (.N 4056956 2 .E .E) (.N 4057007 9 .E .E)) (.N 4057966 2 (.N 4057039 9 .E .E) .E)) (.N 4057978 2 (.N 4057975 9 (.N 4057974 2 .E .E) .E) (.N 4057980 2 (.N 4057979 9 .E .E) .E))))))))) (.N 15694803 6 (.N 8114078 4 (.N 4125628 2 (.N 4058974 9 (.N 4058606 9 (.N 4058490 2 (.N 4058076 2 (.N 4058071 9 (.N 4058063 9 (.N 4058062 2 .E .E) (.N 4058070 2 .E .E)) (.N 4058075 9 (.N 4058074 2 .E .E) .E)) (.N 4058478 2 (.N 4058078 9 (.N 4058077 9 .E .E) (.N 4058079 16 .E .E)) (.N 4058486 2 (.N 4058479 9 .E .E) .E))) (.N 4058598 2 (.N 4058543 9 (.N 4058492 2 (.N 4058491 9 .E .E) (.N 4058542 2 .E .E)) (.N 4058575 9 (.N 4058574 2 .E .E) .E)) (.N 4058603 9 (.N 4058602 2 (.N 4058599 9 .E .E) .E) (.N 4058605 9 (.N 4058604 2 .E .E) .E)))) (.N 4058934 2 (.N 4058747 9 (.N 4058742 2 (.N 4058734 2 (.N 4058607 16 .E .E) (.N 4058735 9 .E .E)) (.N 4058746 2 (.N 4058743 9 .E .E) .E)) (.N 4058831 9 (.N 4058749 9 (.N 4058748 2 .E .E) (.N 4058830 2 .E .E)) (.N 4058927 9 (.N 4058926 2 .E .E) .E))) (.N 4058958 2 (.N 4058940 2 (.N 4058938 2 (.N 4058935 9 .E .E) (.N 4058939 9 .E .E)) (.N 4058942 9 (.N 4058941 9 .E .E) .E)) (.N 4058970 2 (.N 4058966 2 (.N 4058959 9 .E .E) .E) (.N 4058972 2 (.N 4058971 9 .E .E) .E))))) (.N 4110269 9 (.N 4059001 9 (.N 4058990 9 (.N 4058987 9 (.N 4058983 9 (.N 4058982 2 .E .E) (.N 4058986 2 .E .E)) (.N 4058989 9 (.N 4058988 2 .E .E) .E)) (.N 4058996 2 (.N 4058994 2 (.N 4058991 16 .E .E) (.N 4058995 9 .E .E)) (.N 4059000 2 (.N 4058998 9 .E .E) .E))) (.N 4060079 9 (.N 4059022 2 (.N 4059003 16 (.N 4059002 9 .E .E) (.N 4059004 9 .E .E)) (.N 4060078 2 (.N 4059023 9 .E .E) .E)) (.N 4060092 2 (.N 4060090 2 (.N 4060086 2 .E .E) .E) (.N 4110268 2 (.N 4060094 9 .E .E) .E)))) (.N 4120247 9 (.N 4118460 2 (.N 4118455 9 (.N 4118447 9 (.N 4118446 2 .E .E) (.N 4118454 2 .E .E)) (.N 4118459 9 (.N 4118458 2 .E .E) .E)) (.N 4120014 2 (.N 4118462 9 (.N 4118461 9 .E .E) .E) (.N 4120246 2 (.N 4120015 9 .E .E) .E))) (.N 4122575 9 (.N 4122556 2 (.N 4120253 9 (.N 4120252 2 .E .E) (.N 4122492 2 .E .E)) (.N 4122574 2 (.N 4122557 9 .E .E) .E)) (.N 4122587 9 (.N 4122586 2 (.N 4122582 2 .E .E) .E) (.N 4122590 9 (.N 4122588 2 .E .E) .E)))))) (.N 7847150 4 (.N 4126606 2 (.N 4126159 9 (.N 4126135 9 (.N 4126126 2 (.N 4126062 2 (.N 4125629 9 .E .E) (.N 4126063 9 .E .E)) (.N 4126134 2 (.N 4126127 9 .E .E) .E)) (.N 4126141 9 (.N 4126139 9 (.N 4126138 2 .E .E) (.N 4126140 2 .E .E)) (.N 4126158 2 (.N 4126142 9 .E .E) .E))) (.N 4126190 9 (.N 4126187 9 (.N 4126183 9 (.N 4126182 2 .E .E) (.N 4126186 2 .E .E)) (.N 4126189 9 (.N 4126188 2 .E .E) .E)) (.N 4126397 9 (.N 4126396 2 (.N 4126191 16 .E .E) .E) (.N 4126525 9 (.N 4126524 2 .E .E) .E)))) (.N 4126648 2 (.N 4126621 9 (.N 4126618 2 (.N 4126614 2 (.N 4126607 9 .E .E) (.N 4126615 9 .E .E)) (.N 4126620 2 (.N 4126619 9 .E .E) .E)) (.N 4126637 9 (.N 4126623 16 (.N 4126622 9 .E .E) (.N 4126636 2 .E .E)) (.N 4126645 9 (.N 4126644 2 .E .E) .E))) (.N 7843705 4 (.N 7827357 4 (.N 4126652 9 (.N 4126649 9 .E .E) (.N 4126653 16 .E .E)) (.N 7843693 4 (.N 7843678 4 .E .E) .E)) (.N 7845820 4 (.N 7845805 4 (.N 7843708 4 .E .E) .E) (.N 7847149 4 (.N 7847133 4 .E .E) .E))))) (.N 7851934 4 (.N 7847375 11 (.N 7847290 4 (.N 7847277 4 (.N 7847157 4 (.N 7847151 11 .E .E) (.N 7847161 4 .E .E)) (.N 7847279 11 (.N 7847278 4 .E .E) .E)) (.N 7847356 4 (.N 7847342 4 (.N 7847341 4 .E .E) (.N 7847343 11 .E .E)) (.N 7847374 4 (.N 7847373 4 .E .E) .E))) (.N 7847404 4 (.N 7847401 4 (.N 7847398 4 (.N 7847397 4 .E .E) (.N 7847399 11 .E .E)) (.N 7847403 11 (.N 7847402 4 .E .E) .E)) (.N 7847407 18 (.N 7847406 11 (.N 7847405 11 .E .E) .E) (.N 7851933 4 (.N 7851769 4 .E .E) .E)))) (.N 8092634 4 (.N 8092510 4 (.N 8092382 4 (.N 8089438 4 (.N 7851935 11 .E .E) (.N 8092381 4 .E .E)) (.N 8092405 4 (.N 8092383 11 .E .E) .E)) (.N 8092622 4 (.N 8092621 4 (.N 8092574 4 .E .E) .E) (.N 8092630 4 (.N 8092623 11 .E .E) .E))) (.N 8113909 4 (.N 8113886 4 (.N 8092638 11 (.N 8092636 4 .E .E) (.N 8113885 4 .E .E)) (.N 8113901 4 (.N 8113887 11 .E .E) .E)) (.N 8113913 4 (.N 8113911 11 (.N 8113910 4 .E .E) .E) (.N 8114077 4 (.N 8114014 4 .E .E) .E))))))) (.N 8245174 4 (.N 8117945 4 (.N 8117469 4 (.N 8116156 4 (.N 8115962 4 (.N 8115957 4 (.N 8115934 4 (.N 8114079 11 .E .E) (.N 8115950 4 .E .E)) (.N 8115959 11 (.N 8115958 4 .E .E) .E)) (.N 8116143 11 (.N 8116141 4 (.N 8116126 4 .E .E) (.N 8116142 4 .E .E)) (.N 8116154 4 (.N 8116150 4 .E .E) .E))) (.N 8117150 4 (.N 8116982 4 (.N 8116958 4 (.N 8116158 11 .E .E) (.N 8116981 4 .E .E)) (.N 8117086 4 (.N 8116983 11 .E .E) .E)) (.N 8117210 4 (.N 8117206 4 (.N 8117198 4 .E .E) .E) (.N 8117214 11 (.N 8117212 4 .E .E) .E)))) (.N 8117870 4 (.N 8117494 4 (.N 8117486 4 (.N 8117471 11 (.N 8117470 4 .E .E) (.N 8117485 4 .E .E)) (.N 8117493 4 (.N 8117487 11 .E .E) .E)) (.N 8117499 11 (.N 8117497 4 (.N 8117495 11 .E .E) (.N 8117498 4 .E .E)) (.N 8117854 4 (.N 8117662 4 .E .E) .E))) (.N 8117918 4 (.N 8117882 4 (.N 8117878 4 (.N 8117877 4 .E .E) (.N 8117879 11 .E .E)) (.N 8117917 4 (.N 8117884 4 .E .E) .E)) (.N 8117941 4 (.N 8117933 4 (.N 8117919 11 .E .E) .E) (.N 8117943 11 (.N 8117942 4 .E .E) .E))))) (.N 8220537 4 (.N 8118001 4 (.N 8117978 4 (.N 8117973 4 (.N 8117949 11 (.N 8117948 4 .E .E) (.N 8117966 4 .E .E)) (.N 8117975 11 (.N 8117974 4 .E .E) .E)) (.N 8117990 4 (.N 8117982 11 (.N 8117980 4 .E .E) (.N 8117989 4 .E .E)) (.N 8117996 4 (.N 8117991 11 .E .E) .E))) (.N 8118008 4 (.N 8118005 11 (.N 8118003 11 (.N 8118002 4 .E .E) (.N 8118004 4 .E .E)) (.N 8118007 18 (.N 8118006 11 .E .E) .E)) (.N 8120173 4 (.N 8120158 4 (.N 8118046 4 .E .E) .E) (.N 8120188 4 (.N 8120185 4 .E .E) .E)))) (.N 8240493 4 (.N 8236918 4 (.N 8236909 4 (.N 8220539 11 (.N 8220538 4 .E .E) (.N 8236894 4 .E .E)) (.N 8236911 11 (.N 8236910 4 .E .E) .E)) (.N 8236923 11 (.N 8236922 4 (.N 8236921 4 .E .E) .E) (.N 8240030 4 (.N 8236924 4 .E .E) .E))) (.N 8245115 11 (.N 8244985 4 (.N 8240495 11 (.N 8240494 4 .E .E) (.N 8240506 4 .E .E)) (.N 8245114 4 (.N 8245113 4 .E .E) .E)) (.N 8245151 11 (.N 8245150 4 (.N 8245149 4 .E .E) .E) (.N 8245173 4 (.N 8245165 4 .E .E) .E)))))) (.N 8253238 4 (.N 8252319 11 (.N 8252269 4 (.N 8251259 11 (.N 8245181 11 (.N 8245177 4 (.N 8245175 11 .E .E) (.N 8245180 4 .E .E)) (.N 8251258 4 (.N 8251257 4 .E .E) .E)) (.N 8252253 4 (.N 8252126 4 (.N 8252125 4 .E .E) (.N 8252127 11 .E .E)) (.N 8252255 11 (.N 8252254 4 .E .E) .E))) (.N 8252282 4 (.N 8252278 4 (.N 8252271 11 (.N 8252270 4 .E .E) (.N 8252277 4 .E .E)) (.N 8252281 4 (.N 8252279 11 .E .E) .E)) (.N 8252285 11 (.N 8252284 4 (.N 8252283 11 .E .E) .E) (.N 8252318 4 (.N 8252317 4 .E .E) .E)))) (.N 8252793 4 (.N 8252377 4 (.N 8252373 4 (.N 8252366 4 (.N 8252365 4 .E .E) (.N 8252367 11 .E .E)) (.N 8252375 11 (.N 8252374 4 .E .E) .E)) (.N 8252381 11 (.N 8252379 11 (.N 8252378 4 .E .E) (.N 8252380 4 .E .E)) (.N 8252383 18 (.N 8252382 11 .E .E) .E))) (.N 8253214 4 (.N 8253050 4 (.N 8252795 11 (.N 8252794 4 .E .E) (.N 8253049 4 .E .E)) (.N 8253213 4 (.N 8253051 11 .E .E) .E)) (.N 8253230 4 (.N 8253229 4 (.N 8253215 11 .E .E) .E) (.N 8253237 4 (.N 8253231 11 .E .E) .E))))) (.N 15691641 6 (.N 8253297 4 (.N 8253246 11 (.N 8253243 11 (.N 8253241 4 (.N 8253239 11 .E .E) (.N 8253242 4 .E .E)) (.N 8253245 11 (.N 8253244 4 .E .E) .E)) (.N 8253289 4 (.N 8253274 4 (.N 8253273 4 .E .E) (.N 8253275 11 .E .E)) (.N 8253291 11 (.N 8253290 4 .E .E) .E))) (.N 15654715 6 (.N 8253305 11 (.N 8253299 11 (.N 8253298 4 .E .E) (.N 8253304 4 .E .E)) (.N 8253307 18 (.N 8253306 11 .E .E) .E)) (.N 15687411 6 (.N 15687387 6 (.N 15687357 6 .E .E) .E) (.N 15691611 6 (.N 15687417 6 .E .E) .E)))) (.N 15694683 6 (.N 15694323 6 (.N 15694302 6 (.N 15694299 6 (.N 15694267 6 .E .E) (.N 15694301 6 .E .E)) (.N 15694315 6 (.N 15694303 13 .E .E) .E)) (.N 15694558 6 (.N 15694557 6 (.N 15694555 6 .E .E) .E) (.N 15694581 6 (.N 15694559 13 .E .E) .E))) (.N 15694750 6 (.N 15694713 6 (.N 15694686 6 (.N 15694685 6 .E .E) (.N 15694687 13 .E .E)) (.N 15694749 6 (.N 15694747 6 .E .E) .E)) (.N 15694797 6 (.N 15694795 6 (.N 15694751 13 .E .E) .E) (.N 15694799 13 (.N 15694798 6 .E .E) .E)))))))) (.N 31388606 8 (.N 16473819 6 (.N 16234413 6 (.N 16185269 6 (.N 15703870 6 (.N 15694812 6 (.N 15694809 6 (.N 15694806 6 (.N 15694805 6 .E .E) (.N 15694807 13 .E .E)) (.N 15694811 13 (.N 15694810 6 .E .E) .E)) (.N 15703539 6 (.N 15694814 13 (.N 15694813 13 .E .E) (.N 15694815 20 .E .E)) (.N 15703869 6 (.N 15703867 6 .E .E) .E))) (.N 16185149 6 (.N 16184766 6 (.N 16184763 6 (.N 16178877 6 .E .E) (.N 16184765 6 .E .E)) (.N 16185021 6 (.N 16184811 6 .E .E) .E)) (.N 16185246 6 (.N 16185245 6 (.N 16185243 6 .E .E) .E) (.N 16185261 6 (.N 16185247 13 .E .E) .E)))) (.N 16231918 6 (.N 16227822 6 (.N 16227774 6 (.N 16185276 6 (.N 16185273 6 .E .E) (.N 16185277 13 .E .E)) (.N 16227821 6 (.N 16227819 6 .E .E) .E)) (.N 16231869 6 (.N 16228029 6 (.N 16227823 13 .E .E) (.N 16228158 6 .E .E)) (.N 16231917 6 (.N 16231915 6 .E .E) .E))) (.N 16232316 6 (.N 16232286 6 (.N 16232253 6 (.N 16231919 13 .E .E) (.N 16232283 6 .E .E)) (.N 16232313 6 (.N 16232301 6 .E .E) .E)) (.N 16233966 6 (.N 16233965 6 (.N 16233963 6 .E .E) .E) (.N 16234173 6 (.N 16233967 13 .E .E) .E))))) (.N 16235964 6 (.N 16235759 13 (.N 16234991 13 (.N 16234987 6 (.N 16234942 6 (.N 16234428 6 .E .E) (.N 16234974 6 .E .E)) (.N 16234990 6 (.N 16234989 6 .E .E) .E)) (.N 16235755 6 (.N 16235709 6 (.N 16234998 6 .E .E) (.N 16235741 6 .E .E)) (.N 16235758 6 (.N 16235757 6 .E .E) .E))) (.N 16235887 13 (.N 16235883 6 (.N 16235769 6 (.N 16235765 6 .E .E) (.N 16235838 6 .E .E)) (.N 16235886 6 (.N 16235885 6 .E .E) .E)) (.N 16235949 6 (.N 16235947 6 (.N 16235898 6 .E .E) .E) (.N 16235951 13 (.N 16235950 6 .E .E) .E)))) (.N 16236013 13 (.N 16236006 6 (.N 16235983 13 (.N 16235981 6 (.N 16235979 6 .E .E) (.N 16235982 6 .E .E)) (.N 16236005 6 (.N 16236003 6 .E .E) .E)) (.N 16236010 6 (.N 16236009 6 (.N 16236007 13 .E .E) .E) (.N 16236012 6 (.N 16236011 13 .E .E) .E))) (.N 16240377 6 (.N 16240317 6 (.N 16236015 20 (.N 16236014 13 .E .E) (.N 16236093 6 .E .E)) (.N 16240371 6 (.N 16240347 6 .E .E) .E)) (.N 16441078 6 (.N 16441077 6 (.N 16441075 6 .E .E) .E) (.N 16473789 6 (.N 16441079 13 .E .E) .E)))))) (.N 16506103 13 (.N 16504507 6 (.N 16481013 6 (.N 16473846 6 (.N 16473837 6 (.N 16473822 6 (.N 16473821 6 .E .E) (.N 16473823 13 .E .E)) (.N 16473845 6 (.N 16473843 6 .E .E) .E)) (.N 16480989 6 (.N 16473849 6 (.N 16473847 13 .E .E) (.N 16480987 6 .E .E)) (.N 16480991 13 (.N 16480990 6 .E .E) .E))) (.N 16490362 6 (.N 16490231 13 (.N 16490229 6 (.N 16490227 6 .E .E) (.N 16490230 6 .E .E)) (.N 16490350 6 (.N 16490302 6 .E .E) .E)) (.N 16502518 6 (.N 16502517 6 (.N 16502515 6 .E .E) .E) (.N 16504254 6 (.N 16502519 13 .E .E) .E)))) (.N 16504750 6 (.N 16504566 6 (.N 16504558 6 (.N 16504510 6 (.N 16504509 6 .E .E) (.N 16504542 6 .E .E)) (.N 16504565 6 (.N 16504563 6 .E .E) .E)) (.N 16504734 6 (.N 16504570 6 (.N 16504567 13 .E .E) (.N 16504638 6 .E .E)) (.N 16504749 6 (.N 16504747 6 .E .E) .E))) (.N 16505589 6 (.N 16504764 6 (.N 16504758 6 (.N 16504751 13 .E .E) (.N 16504762 6 .E .E)) (.N 16505587 6 (.N 16504766 13 .E .E) .E)) (.N 16506099 6 (.N 16505591 13 (.N 16505590 6 .E .E) .E) (.N 16506102 6 (.N 16506101 6 .E .E) .E))))) (.N 16506612 6 (.N 16506550 6 (.N 16506485 6 (.N 16506462 6 (.N 16506429 6 (.N 16506427 6 .E .E) (.N 16506430 6 .E .E)) (.N 16506483 6 (.N 16506478 6 .E .E) .E)) (.N 16506492 6 (.N 16506487 13 (.N 16506486 6 .E .E) (.N 16506490 6 .E .E)) (.N 16506549 6 (.N 16506547 6 .E .E) .E))) (.N 16506597 6 (.N 16506582 6 (.N 16506579 6 (.N 16506551 13 .E .E) (.N 16506581 6 .E .E)) (.N 16506595 6 (.N 16506583 13 .E .E) .E)) (.N 16506609 6 (.N 16506599 13 (.N 16506598 6 .E .E) .E) (.N 16506611 13 (.N 16506610 6 .E .E) .E)))) (.N 31374835 8 (.N 31374715 8 (.N 31309430 1 (.N 16506614 13 (.N 16506613 13 .E .E) (.N 16506615 20 .E .E)) (.N 31374714 1 (.N 31309431 8 .E .E) .E)) (.N 31374822 1 (.N 31374775 8 (.N 31374774 1 .E .E) .E) (.N 31374834 1 (.N 31374823 8 .E .E) .E))) (.N 31388598 1 (.N 31383283 8 (.N 31383223 8 (.N 31383222 1 .E .E) (.N 31383282 1 .E .E)) (.N 31388535 8 (.N 31388534 1 .E .E) .E)) (.N 31388603 8 (.N 31388602 1 (.N 31388599 8 .E .E) .E) (.N 31388605 8 (.N 31388604 1 .E .E) .E))))))) (.N 32455647 15 (.N 31389626 8 (.N 31389500 1 (.N 31389366 1 (.N 31389114 1 (.N 31388647 8 (.N 31388631 8 (.N 31388630 1 .E .E) (.N 31388646 1 .E .E)) (.N 31389111 8 (.N 31389110 1 .E .E) .E)) (.N 31389118 8 (.N 31389116 1 (.N 31389115 8 .E .E) (.N 31389117 8 .E .E)) (.N 31389163 8 (.N 31389162 1 .E .E) .E))) (.N 31389426 1 (.N 31389372 1 (.N 31389370 1 (.N 31389367 8 .E .E) (.N 31389371 8 .E .E)) (.N 31389374 8 (.N 31389373 8 .E .E) .E)) (.N 31389495 8 (.N 31389494 1 (.N 31389427 8 .E .E) .E) (.N 31389499 8 (.N 31389498 1 .E .E) .E)))) (.N 31389611 8 (.N 31389596 1 (.N 31389591 8 (.N 31389502 8 (.N 31389501 8 .E .E) (.N 31389590 1 .E .E)) (.N 31389595 8 (.N 31389594 1 .E .E) .E)) (.N 31389606 1 (.N 31389598 8 (.N 31389597 8 .E .E) (.N 31389599 15 .E .E)) (.N 31389610 1 (.N 31389607 8 .E .E) .E))) (.N 31389620 1 (.N 31389615 15 (.N 31389613 8 (.N 31389612 1 .E .E) (.N 31389614 8 .E .E)) (.N 31389619 8 (.N 31389618 1 .E .E) .E)) (.N 31389623 15 (.N 31389622 8 (.N 31389621 8 .E .E) .E) (.N 31389625 8 (.N 31389624 1 .E .E) .E))))) (.N 32370486 1 (.N 32357755 8 (.N 31407734 1 (.N 31389630 15 (.N 31389628 8 (.N 31389627 15 .E .E) (.N 31389629 15 .E .E)) (.N 31407079 8 (.N 31407078 1 .E .E) .E)) (.N 31407740 1 (.N 31407738 1 (.N 31407735 8 .E .E) (.N 31407739 8 .E .E)) (.N 32357754 1 (.N 31407741 8 .E .E) .E))) (.N 32369622 1 (.N 32369531 8 (.N 32369527 8 (.N 32369526 1 .E .E) (.N 32369530 1 .E .E)) (.N 32369533 8 (.N 32369532 1 .E .E) .E)) (.N 32370043 8 (.N 32370042 1 (.N 32369623 8 .E .E) .E) (.N 32370299 8 (.N 32370298 1 .E .E) .E)))) (.N 32370552 1 (.N 32370522 1 (.N 32370492 1 (.N 32370490 1 (.N 32370487 8 .E .E) (.N 32370491 8 .E .E)) (.N 32370494 8 (.N 32370493 8 .E .E) .E)) (.N 32370539 8 (.N 32370538 1 (.N 32370523 8 .E .E) .E) (.N 32370547 8 (.N 32370546 1 .E .E) .E))) (.N 32455639 8 (.N 32455548 1 (.N 32370554 8 (.N 32370553 8 .E .E) (.N 32370555 15 .E .E)) (.N 32455638 1 (.N 32455549 8 .E .E) .E)) (.N 32455644 1 (.N 32455643 8 (.N 32455642 1 .E .E) .E) (.N 32455646 8 (.N 32455645 8 .E .E) .E)))))) (.N 32469997 8 (.N 32467926 1 (.N 32463839 15 (.N 32463830 1 (.N 32456317 8 (.N 32456059 8 (.N 32456058 1 .E .E) (.N 32456316 1 .E .E)) (.N 32463739 8 (.N 32463738 1 .E .E) .E)) (.N 32463836 1 (.N 32463834 1 (.N 32463831 8 .E .E) (.N 32463835 8 .E .E)) (.N 32463838 8 (.N 32463837 8 .E .E) .E))) (.N 32464602 1 (.N 32464567 8 (.N 32464507 8 (.N 32464506 1 .E .E) (.N 32464566 1 .E .E)) (.N 32464573 8 (.N 32464572 1 .E .E) .E)) (.N 32464627 8 (.N 32464626 1 (.N 32464603 8 .E .E) .E) (.N 32464633 8 (.N 32464632 1 .E .E) .E)))) (.N 32469884 1 (.N 32467935 15 (.N 32467932 1 (.N 32467930 1 (.N 32467927 8 .E .E) (.N 32467931 8 .E .E)) (.N 32467934 8 (.N 32467933 8 .E .E) .E)) (.N 32468827 8 (.N 32468347 8 (.N 32468346 1 .E .E) (.N 32468826 1 .E .E)) (.N 32468857 8 (.N 32468856 1 .E .E) .E))) (.N 32469979 8 (.N 32469974 1 (.N 32469948 1 (.N 32469885 8 .E .E) (.N 32469949 8 .E .E)) (.N 32469978 1 (.N 32469975 8 .E .E) .E)) (.N 32469982 8 (.N 32469981 8 (.N 32469980 1 .E .E) .E) (.N 32469996 1 (.N 32469983 15 .E .E) .E))))) (.N 32471796 1 (.N 32471531 8 (.N 32471514 1 (.N 32471483 8 (.N 32471419 8 (.N 32471418 1 .E .E) (.N 32471482 1 .E .E)) (.N 32471511 8 (.N 32471510 1 .E .E) .E)) (.N 32471518 8 (.N 32471516 1 (.N 32471515 8 .E .E) (.N 32471517 8 .E .E)) (.N 32471530 1 (.N 32471519 15 .E .E) .E))) (.N 32471770 1 (.N 32471677 8 (.N 32471539 8 (.N 32471538 1 .E .E) (.N 32471676 1 .E .E)) (.N 32471767 8 (.N 32471766 1 .E .E) .E)) (.N 32471773 8 (.N 32471772 1 (.N 32471771 8 .E .E) .E) (.N 32471775 15 (.N 32471774 8 .E .E) .E)))) (.N 32471959 8 (.N 32471901 8 (.N 32471898 1 (.N 32471894 1 (.N 32471797 8 .E .E) (.N 32471895 8 .E .E)) (.N 32471900 1 (.N 32471899 8 .E .E) .E)) (.N 32471928 1 (.N 32471903 15 (.N 32471902 8 .E .E) .E) (.N 32471958 1 (.N 32471929 8 .E .E) .E))) (.N 32472006 1 (.N 32471965 8 (.N 32471963 8 (.N 32471962 1 .E .E) (.N 32471964 1 .E .E)) (.N 32471967 15 (.N 32471966 8 .E .E) .E)) (.N 32472011 8 (.N 32472010 1 (.N 32472007 8 .E .E) .E) (.N 32472013 8 (.N 32472012 1 .E .E) .E)))))))))) (.N 131528607 12 (.N 64961389 3 (.N 62777206 3 (.N 33009469 8 (.N 32947699 8 (.N 32882151 8 (.N 32472030 15 (.N 32472023 15 (.N 32472020 1 (.N 32472018 1 (.N 32472015 15 .E .E) (.N 32472019 8 .E .E)) (.N 32472022 8 (.N 32472021 8 .E .E) .E)) (.N 32472027 15 (.N 32472025 8 (.N 32472024 1 .E .E) (.N 32472026 8 .E .E)) (.N 32472029 15 (.N 32472028 8 .E .E) .E))) (.N 32480695 8 (.N 32480634 1 (.N 32472186 1 (.N 32472031 22 .E .E) (.N 32472187 8 .E .E)) (.N 32480694 1 (.N 32480635 8 .E .E) .E)) (.N 32480754 1 (.N 32480743 8 (.N 32480742 1 .E .E) .E) (.N 32882150 1 (.N 32480755 8 .E .E) .E)))) (.N 32947645 8 (.N 32947578 1 (.N 32882157 8 (.N 32882155 8 (.N 32882154 1 .E .E) (.N 32882156 1 .E .E)) (.N 32882159 15 (.N 32882158 8 .E .E) .E)) (.N 32947642 1 (.N 32947638 1 (.N 32947579 8 .E .E) (.N 32947639 8 .E .E)) (.N 32947644 1 (.N 32947643 8 .E .E) .E))) (.N 32947691 8 (.N 32947686 1 (.N 32947674 1 (.N 32947646 8 .E .E) (.N 32947675 8 .E .E)) (.N 32947690 1 (.N 32947687 8 .E .E) .E)) (.N 32947694 8 (.N 32947693 8 (.N 32947692 1 .E .E) .E) (.N 32947698 1 (.N 32947695 15 .E .E) .E))))) (.N 33005035 8 (.N 32980460 1 (.N 32961982 8 (.N 32961979 8 (.N 32961975 8 (.N 32961974 1 .E .E) (.N 32961978 1 .E .E)) (.N 32961981 8 (.N 32961980 1 .E .E) .E)) (.N 32980455 8 (.N 32962027 8 (.N 32962026 1 .E .E) (.N 32980454 1 .E .E)) (.N 32980459 8 (.N 32980458 1 .E .E) .E))) (.N 32980701 8 (.N 32980604 1 (.N 32980462 8 (.N 32980461 8 .E .E) (.N 32980463 15 .E .E)) (.N 32980700 1 (.N 32980605 8 .E .E) .E)) (.N 33005030 1 (.N 32980725 8 (.N 32980724 1 .E .E) .E) (.N 33005034 1 (.N 33005031 8 .E .E) .E)))) (.N 33009116 1 (.N 33009014 1 (.N 33005039 15 (.N 33005037 8 (.N 33005036 1 .E .E) (.N 33005038 8 .E .E)) (.N 33008509 8 (.N 33008508 1 .E .E) .E)) (.N 33009020 1 (.N 33009019 8 (.N 33009018 1 .E .E) .E) (.N 33009085 8 (.N 33009084 1 .E .E) .E))) (.N 33009134 8 (.N 33009131 8 (.N 33009127 8 (.N 33009126 1 .E .E) (.N 33009130 1 .E .E)) (.N 33009133 8 (.N 33009132 1 .E .E) .E)) (.N 33009276 1 (.N 33009140 1 (.N 33009135 15 .E .E) .E) (.N 33009468 1 (.N 33009277 8 .E .E) .E)))))) (.N 33013100 1 (.N 33012207 15 (.N 33011178 1 (.N 33009517 8 (.N 33009500 1 (.N 33009498 1 (.N 33009494 1 .E .E) (.N 33009499 8 .E .E)) (.N 33009516 1 (.N 33009502 8 .E .E) .E)) (.N 33009532 8 (.N 33009528 1 (.N 33009524 1 .E .E) (.N 33009529 8 .E .E)) (.N 33011175 8 (.N 33011174 1 .E .E) .E))) (.N 33012199 8 (.N 33011182 8 (.N 33011180 1 (.N 33011179 8 .E .E) (.N 33011181 8 .E .E)) (.N 33012198 1 (.N 33011183 15 .E .E) .E)) (.N 33012204 1 (.N 33012203 8 (.N 33012202 1 .E .E) .E) (.N 33012206 8 (.N 33012205 8 .E .E) .E)))) (.N 33012971 8 (.N 33012924 1 (.N 33012859 8 (.N 33012855 8 (.N 33012854 1 .E .E) (.N 33012858 1 .E .E)) (.N 33012861 8 (.N 33012860 1 .E .E) .E)) (.N 33012966 1 (.N 33012956 1 (.N 33012925 8 .E .E) (.N 33012957 8 .E .E)) (.N 33012970 1 (.N 33012967 8 .E .E) .E))) (.N 33012984 1 (.N 33012975 15 (.N 33012973 8 (.N 33012972 1 .E .E) (.N 33012974 8 .E .E)) (.N 33012981 8 (.N 33012980 1 .E .E) .E)) (.N 33013095 8 (.N 33013094 1 (.N 33012985 8 .E .E) .E) (.N 33013099 8 (.N 33013098 1 .E .E) .E))))) (.N 33013225 8 (.N 33013194 1 (.N 33013163 8 (.N 33013158 1 (.N 33013102 8 (.N 33013101 8 .E .E) (.N 33013103 15 .E .E)) (.N 33013162 1 (.N 33013159 8 .E .E) .E)) (.N 33013167 15 (.N 33013165 8 (.N 33013164 1 .E .E) (.N 33013166 8 .E .E)) (.N 33013191 8 (.N 33013190 1 .E .E) .E))) (.N 33013219 8 (.N 33013198 8 (.N 33013196 1 (.N 33013195 8 .E .E) (.N 33013197 8 .E .E)) (.N 33013218 1 (.N 33013199 15 .E .E) .E)) (.N 33013222 8 (.N 33013221 8 (.N 33013220 1 .E .E) .E) (.N 33013224 1 (.N 33013223 15 .E .E) .E)))) (.N 62749549 3 (.N 62618861 3 (.N 33013229 15 (.N 33013227 15 (.N 33013226 8 .E .E) (.N 33013228 8 .E .E)) (.N 33013231 22 (.N 33013230 15 .E .E) .E)) (.N 62749429 3 (.N 62618863 10 (.N 62618862 3 .E .E) .E) (.N 62749431 10 (.N 62749430 3 .E .E) .E))) (.N 62749670 3 (.N 62749646 3 (.N 62749551 10 (.N 62749550 3 .E .E) (.N 62749645 3 .E .E)) (.N 62749669 3 (.N 62749647 10 .E .E) .E)) (.N 62766566 3 (.N 62766446 3 (.N 62749671 10 .E .E) .E) (.N 62777198 3 (.N 62777070 3 .E .E) .E))))))) (.N 64912633 3 (.N 62814157 3 (.N 62778998 3 (.N 62778234 3 (.N 62778221 3 (.N 62777293 3 (.N 62777212 3 (.N 62777210 3 .E .E) (.N 62777262 3 .E .E)) (.N 62777295 10 (.N 62777294 3 .E .E) .E)) (.N 62778230 3 (.N 62778223 10 (.N 62778222 3 .E .E) (.N 62778229 3 .E .E)) (.N 62778233 3 (.N 62778231 10 .E .E) .E))) (.N 62778734 3 (.N 62778325 3 (.N 62778236 3 (.N 62778235 10 .E .E) (.N 62778237 10 .E .E)) (.N 62778327 10 (.N 62778326 3 .E .E) .E)) (.N 62778748 3 (.N 62778746 3 (.N 62778742 3 .E .E) .E) (.N 62778990 3 (.N 62778854 3 .E .E) .E)))) (.N 62779227 10 (.N 62779198 10 (.N 62779190 3 (.N 62779004 3 (.N 62779002 3 .E .E) (.N 62779182 3 .E .E)) (.N 62779196 3 (.N 62779194 3 .E .E) .E)) (.N 62779222 3 (.N 62779214 3 (.N 62779213 3 .E .E) (.N 62779215 10 .E .E)) (.N 62779226 3 (.N 62779225 3 .E .E) .E))) (.N 62779250 3 (.N 62779242 3 (.N 62779230 10 (.N 62779228 3 .E .E) (.N 62779238 3 .E .E)) (.N 62779246 10 (.N 62779244 3 .E .E) .E)) (.N 62779256 3 (.N 62779254 10 (.N 62779252 3 .E .E) .E) (.N 62779260 10 (.N 62779258 10 .E .E) .E))))) (.N 64741046 3 (.N 64715511 10 (.N 62815478 3 (.N 62815470 3 (.N 62814159 10 (.N 62814158 3 .E .E) (.N 62815469 3 .E .E)) (.N 62815477 3 (.N 62815471 10 .E .E) .E)) (.N 62815483 10 (.N 62815481 3 (.N 62815479 10 .E .E) (.N 62815482 3 .E .E)) (.N 64715510 3 (.N 64715509 3 .E .E) .E))) (.N 64740087 10 (.N 64739246 3 (.N 64739062 3 (.N 64739054 3 .E .E) (.N 64739066 3 .E .E)) (.N 64740086 3 (.N 64740085 3 .E .E) .E)) (.N 64740982 3 (.N 64740974 3 (.N 64740598 3 .E .E) .E) (.N 64740988 3 (.N 64740986 3 .E .E) .E)))) (.N 64911279 10 (.N 64741110 10 (.N 64741094 3 (.N 64741078 3 (.N 64741077 3 .E .E) (.N 64741079 10 .E .E)) (.N 64741108 3 (.N 64741106 3 .E .E) .E)) (.N 64911099 10 (.N 64911098 3 (.N 64911097 3 .E .E) .E) (.N 64911278 3 (.N 64911277 3 .E .E) .E))) (.N 64911292 3 (.N 64911289 3 (.N 64911286 3 (.N 64911285 3 .E .E) (.N 64911287 10 .E .E)) (.N 64911291 10 (.N 64911290 3 .E .E) .E)) (.N 64912117 3 (.N 64911294 10 (.N 64911293 10 .E .E) .E) (.N 64912119 10 (.N 64912118 3 .E .E) .E)))))) (.N 64943062 3 (.N 64939950 3 (.N 64929266 3 (.N 64927676 3 (.N 64927662 3 (.N 64912635 10 (.N 64912634 3 .E .E) (.N 64927478 3 .E .E)) (.N 64927674 3 (.N 64927670 3 .E .E) .E)) (.N 64929146 3 (.N 64929014 3 (.N 64927678 10 .E .E) (.N 64929134 3 .E .E)) (.N 64929254 3 (.N 64929206 3 .E .E) .E))) (.N 64936694 3 (.N 64935868 3 (.N 64935862 3 (.N 64935854 3 .E .E) (.N 64935866 3 .E .E)) (.N 64936693 3 (.N 64935870 10 .E .E) .E)) (.N 64937714 3 (.N 64937654 3 (.N 64936695 10 .E .E) .E) (.N 64939898 3 (.N 64939770 3 .E .E) .E)))) (.N 64943021 3 (.N 64939995 10 (.N 64939966 10 (.N 64939962 3 (.N 64939958 3 .E .E) (.N 64939964 3 .E .E)) (.N 64939994 3 (.N 64939993 3 .E .E) .E)) (.N 64942965 3 (.N 64942838 3 (.N 64942837 3 .E .E) (.N 64942839 10 .E .E)) (.N 64942967 10 (.N 64942966 3 .E .E) .E))) (.N 64943034 3 (.N 64943030 3 (.N 64943023 10 (.N 64943022 3 .E .E) (.N 64943029 3 .E .E)) (.N 64943033 3 (.N 64943031 10 .E .E) .E)) (.N 64943037 10 (.N 64943036 3 (.N 64943035 10 .E .E) .E) (.N 64943061 3 (.N 64943038 10 .E .E) .E))))) (.N 64944022 3 (.N 64943802 3 (.N 64943542 3 (.N 64943079 10 (.N 64943077 3 (.N 64943063 10 .E .E) (.N 64943078 3 .E .E)) (.N 64943534 3 (.N 64943354 3 .E .E) .E)) (.N 64943594 3 (.N 64943548 3 (.N 64943546 3 .E .E) (.N 64943550 10 .E .E)) (.N 64943798 3 (.N 64943790 3 .E .E) .E))) (.N 64943932 3 (.N 64943918 3 (.N 64943806 10 (.N 64943804 3 .E .E) (.N 64943858 3 .E .E)) (.N 64943930 3 (.N 64943926 3 .E .E) .E)) (.N 64944014 3 (.N 64944013 3 (.N 64943934 10 .E .E) .E) (.N 64944021 3 (.N 64944015 10 .E .E) .E)))) (.N 64944050 3 (.N 64944030 10 (.N 64944027 10 (.N 64944025 3 (.N 64944023 10 .E .E) (.N 64944026 3 .E .E)) (.N 64944029 10 (.N 64944028 3 .E .E) .E)) (.N 64944042 3 (.N 64944038 3 (.N 64944031 17 .E .E) .E) (.N 64944046 10 (.N 64944044 3 .E .E) .E))) (.N 64944373 3 (.N 64944058 10 (.N 64944054 10 (.N 64944052 3 .E .E) (.N 64944056 3 .E .E)) (.N 64944062 17 (.N 64944060 10 .E .E) .E)) (.N 64961269 3 (.N 64944375 10 (.N 64944374 3 .E .E) .E) (.N 64961271 10 (.N 64961270 3 .E .E) .E)))))))) (.N 66026191 10 (.N 66018029 3 (.N 65895399 10 (.N 65895279 10 (.N 65764311 10 (.N 64961510 3 (.N 64961486 3 (.N 64961391 10 (.N 64961390 3 .E .E) (.N 64961485 3 .E .E)) (.N 64961509 3 (.N 64961487 10 .E .E) .E)) (.N 65764303 10 (.N 65764301 3 (.N 64961511 10 .E .E) (.N 65764302 3 .E .E)) (.N 65764310 3 (.N 65764309 3 .E .E) .E))) (.N 65764319 17 (.N 65764316 3 (.N 65764314 3 (.N 65764313 3 .E .E) (.N 65764315 10 .E .E)) (.N 65764318 10 (.N 65764317 10 .E .E) .E)) (.N 65895159 10 (.N 65895158 3 (.N 65895157 3 .E .E) .E) (.N 65895278 3 (.N 65895277 3 .E .E) .E)))) (.N 65895375 10 (.N 65895292 3 (.N 65895289 3 (.N 65895286 3 (.N 65895285 3 .E .E) (.N 65895287 10 .E .E)) (.N 65895291 10 (.N 65895290 3 .E .E) .E)) (.N 65895351 10 (.N 65895349 3 (.N 65895293 10 .E .E) (.N 65895350 3 .E .E)) (.N 65895374 3 (.N 65895373 3 .E .E) .E))) (.N 65895388 3 (.N 65895385 3 (.N 65895382 3 (.N 65895381 3 .E .E) (.N 65895383 10 .E .E)) (.N 65895387 10 (.N 65895386 3 .E .E) .E)) (.N 65895391 17 (.N 65895390 10 (.N 65895389 10 .E .E) .E) (.N 65895398 3 (.N 65895397 3 .E .E) .E))))) (.N 65960927 17 (.N 65924055 10 (.N 65923961 3 (.N 65923957 3 (.N 65923950 3 (.N 65923949 3 .E .E) (.N 65923951 10 .E .E)) (.N 65923959 10 (.N 65923958 3 .E .E) .E)) (.N 65923965 10 (.N 65923963 10 (.N 65923962 3 .E .E) (.N 65923964 3 .E .E)) (.N 65924054 3 (.N 65924053 3 .E .E) .E))) (.N 65960921 3 (.N 65960917 3 (.N 65960910 3 (.N 65960909 3 .E .E) (.N 65960911 10 .E .E)) (.N 65960919 10 (.N 65960918 3 .E .E) .E)) (.N 65960924 3 (.N 65960923 10 (.N 65960922 3 .E .E) .E) (.N 65960926 10 (.N 65960925 10 .E .E) .E)))) (.N 66010069 3 (.N 65961449 3 (.N 65961401 3 (.N 65961210 3 (.N 65961209 3 .E .E) (.N 65961211 10 .E .E)) (.N 65961403 10 (.N 65961402 3 .E .E) .E)) (.N 66010061 3 (.N 65961451 10 (.N 65961450 3 .E .E) .E) (.N 66010063 10 (.N 66010062 3 .E .E) .E))) (.N 66010077 10 (.N 66010074 3 (.N 66010071 10 (.N 66010070 3 .E .E) (.N 66010073 3 .E .E)) (.N 66010076 3 (.N 66010075 10 .E .E) .E)) (.N 66017017 3 (.N 66010079 17 (.N 66010078 10 .E .E) .E) (.N 66017019 10 (.N 66017018 3 .E .E) .E)))))) (.N 66022364 3 (.N 66018938 3 (.N 66018263 10 (.N 66018171 10 (.N 66018041 3 (.N 66018038 3 (.N 66018037 3 .E .E) (.N 66018039 10 .E .E)) (.N 66018170 3 (.N 66018169 3 .E .E) .E)) (.N 66018255 10 (.N 66018253 3 (.N 66018233 3 .E .E) (.N 66018254 3 .E .E)) (.N 66018262 3 (.N 66018261 3 .E .E) .E))) (.N 66018271 17 (.N 66018268 3 (.N 66018266 3 (.N 66018265 3 .E .E) (.N 66018267 10 .E .E)) (.N 66018270 10 (.N 66018269 10 .E .E) .E)) (.N 66018554 3 (.N 66018553 3 (.N 66018281 3 .E .E) .E) (.N 66018937 3 (.N 66018555 10 .E .E) .E)))) (.N 66019058 3 (.N 66019004 3 (.N 66018998 3 (.N 66018989 3 (.N 66018939 10 .E .E) (.N 66018997 3 .E .E)) (.N 66019001 3 (.N 66018999 10 .E .E) .E)) (.N 66019035 10 (.N 66019033 3 (.N 66019005 10 .E .E) (.N 66019034 3 .E .E)) (.N 66019057 3 (.N 66019049 3 .E .E) .E))) (.N 66022357 3 (.N 66022349 3 (.N 66019064 3 (.N 66019059 10 .E .E) (.N 66019065 10 .E .E)) (.N 66022351 10 (.N 66022350 3 .E .E) .E)) (.N 66022361 3 (.N 66022359 10 (.N 66022358 3 .E .E) .E) (.N 66022363 10 (.N 66022362 3 .E .E) .E))))) (.N 66025850 3 (.N 66024413 10 (.N 66024405 3 (.N 66024397 3 (.N 66022366 10 (.N 66022365 10 .E .E) (.N 66022367 17 .E .E)) (.N 66024399 10 (.N 66024398 3 .E .E) .E)) (.N 66024410 3 (.N 66024407 10 (.N 66024406 3 .E .E) (.N 66024409 3 .E .E)) (.N 66024412 3 (.N 66024411 10 .E .E) .E))) (.N 66025718 3 (.N 66025710 3 (.N 66024415 17 (.N 66024414 10 .E .E) (.N 66025709 3 .E .E)) (.N 66025717 3 (.N 66025711 10 .E .E) .E)) (.N 66025722 3 (.N 66025721 3 (.N 66025719 10 .E .E) .E) (.N 66025849 3 (.N 66025723 10 .E .E) .E)))) (.N 66025947 10 (.N 66025935 10 (.N 66025915 10 (.N 66025913 3 (.N 66025851 10 .E .E) (.N 66025914 3 .E .E)) (.N 66025934 3 (.N 66025933 3 .E .E) .E)) (.N 66025943 10 (.N 66025942 3 (.N 66025941 3 .E .E) .E) (.N 66025946 3 (.N 66025945 3 .E .E) .E))) (.N 66025963 10 (.N 66025951 17 (.N 66025949 10 (.N 66025948 3 .E .E) (.N 66025950 10 .E .E)) (.N 66025962 3 (.N 66025961 3 .E .E) .E)) (.N 66025971 10 (.N 66025970 3 (.N 66025969 3 .E .E) .E) (.N 66026190 3 (.N 66026189 3 .E .E) .E))))))) (.N 125630941 5 (.N 66026456 3 (.N 66026389 3 (.N 66026325 3 (.N 66026204 3 (.N 66026201 3 (.N 66026198 3 (.N 66026197 3 .E .E) (.N 66026199 10 .E .E)) (.N 66026203 10 (.N 66026202 3 .E .E) .E)) (.N 66026317 3 (.N 66026206 10 (.N 66026205 10 .E .E) (.N 66026207 17 .E .E)) (.N 66026319 10 (.N 66026318 3 .E .E) .E))) (.N 66026333 10 (.N 66026330 3 (.N 66026327 10 (.N 66026326 3 .E .E) (.N 66026329 3 .E .E)) (.N 66026332 3 (.N 66026331 10 .E .E) .E)) (.N 66026381 3 (.N 66026335 17 (.N 66026334 10 .E .E) .E) (.N 66026383 10 (.N 66026382 3 .E .E) .E)))) (.N 66026442 3 (.N 66026397 10 (.N 66026394 3 (.N 66026391 10 (.N 66026390 3 .E .E) (.N 66026393 3 .E .E)) (.N 66026396 3 (.N 66026395 10 .E .E) .E)) (.N 66026438 3 (.N 66026399 17 (.N 66026398 10 .E .E) (.N 66026437 3 .E .E)) (.N 66026441 3 (.N 66026439 10 .E .E) .E))) (.N 66026450 3 (.N 66026446 10 (.N 66026444 3 (.N 66026443 10 .E .E) (.N 66026445 10 .E .E)) (.N 66026449 3 (.N 66026447 17 .E .E) .E)) (.N 66026453 10 (.N 66026452 3 (.N 66026451 10 .E .E) .E) (.N 66026455 17 (.N 66026454 10 .E .E) .E))))) (.N 125554590 5 (.N 125237727 12 (.N 66026463 24 (.N 66026460 10 (.N 66026458 10 (.N 66026457 10 .E .E) (.N 66026459 17 .E .E)) (.N 66026462 17 (.N 66026461 17 .E .E) .E)) (.N 125237723 5 (.N 98286958 2 (.N 98285422 2 .E .E) (.N 98286959 9 .E .E)) (.N 125237726 5 (.N 125237725 5 .E .E) .E))) (.N 125499342 5 (.N 125499293 5 (.N 125499102 5 (.N 125498862 5 .E .E) (.N 125499291 5 .E .E)) (.N 125499295 12 (.N 125499294 5 .E .E) .E)) (.N 125554397 5 (.N 125533133 5 (.N 125532893 5 .E .E) .E) (.N 125554589 5 (.N 125554587 5 .E .E) .E)))) (.N 125558431 12 (.N 125557493 5 (.N 125556470 5 (.N 125556446 5 (.N 125554591 12 .E .E) (.N 125556462 5 .E .E)) (.N 125556654 5 (.N 125556474 5 .E .E) .E)) (.N 125558427 5 (.N 125558396 5 (.N 125557981 5 .E .E) .E) (.N 125558430 5 (.N 125558429 5 .E .E) .E))) (.N 125558520 5 (.N 125558492 5 (.N 125558460 5 (.N 125558454 5 .E .E) (.N 125558485 5 .E .E)) (.N 125558516 5 (.N 125558508 5 .E .E) .E)) (.N 125628318 5 (.N 125628317 5 (.N 125628315 5 .E .E) .E) (.N 125630939 5 (.N 125628319 12 .E .E) .E)))))) (.N 129886157 5 (.N 129825269 5 (.N 129481949 5 (.N 125630963 5 (.N 125630957 5 (.N 125630943 12 (.N 125630942 5 .E .E) (.N 125630955 5 .E .E)) (.N 125630959 12 (.N 125630958 5 .E .E) .E)) (.N 129431022 5 (.N 125630966 5 (.N 125630965 5 .E .E) (.N 125630967 12 .E .E)) (.N 129481197 5 (.N 129480174 5 .E .E) .E))) (.N 129822574 5 (.N 129822198 5 (.N 129482189 5 (.N 129482158 5 .E .E) (.N 129482220 5 .E .E)) (.N 129822558 5 (.N 129822555 5 .E .E) .E)) (.N 129822588 5 (.N 129822586 5 (.N 129822582 5 .E .E) .E) (.N 129825267 5 (.N 129824238 5 .E .E) .E)))) (.N 129873390 5 (.N 129858029 5 (.N 129855341 5 (.N 129825271 12 (.N 129825270 5 .E .E) (.N 129854957 5 .E .E)) (.N 129855356 5 (.N 129855353 5 .E .E) .E)) (.N 129858509 5 (.N 129858293 5 (.N 129858269 5 .E .E) (.N 129858413 5 .E .E)) (.N 129871740 5 (.N 129858533 5 .E .E) .E))) (.N 129886062 5 (.N 129885934 5 (.N 129879990 5 (.N 129879932 5 .E .E) (.N 129885678 5 .E .E)) (.N 129886046 5 (.N 129886043 5 .E .E) .E)) (.N 129886076 5 (.N 129886074 5 (.N 129886070 5 .E .E) .E) (.N 129886155 5 (.N 129886126 5 .E .E) .E))))) (.N 129888116 5 (.N 129888027 5 (.N 129887097 5 (.N 129887069 5 (.N 129886159 12 (.N 129886158 5 .E .E) (.N 129886709 5 .E .E)) (.N 129887093 5 (.N 129887085 5 .E .E) .E)) (.N 129887612 5 (.N 129887101 12 (.N 129887100 5 .E .E) (.N 129887189 5 .E .E)) (.N 129887868 5 (.N 129887837 5 .E .E) .E))) (.N 129888060 5 (.N 129888046 5 (.N 129888030 5 (.N 129888029 5 .E .E) (.N 129888031 12 .E .E)) (.N 129888058 5 (.N 129888054 5 .E .E) .E)) (.N 129888089 5 (.N 129888077 5 (.N 129888062 12 .E .E) .E) (.N 129888108 5 (.N 129888092 5 .E .E) .E)))) (.N 129922782 5 (.N 129922539 5 (.N 129888749 5 (.N 129888124 12 (.N 129888120 5 .E .E) (.N 129888747 5 .E .E)) (.N 129888751 12 (.N 129888750 5 .E .E) .E)) (.N 129922543 12 (.N 129922542 5 (.N 129922541 5 .E .E) .E) (.N 129922781 5 (.N 129922779 5 .E .E) .E))) (.N 129923021 5 (.N 129922974 5 (.N 129922971 5 (.N 129922783 12 .E .E) (.N 129922973 5 .E .E)) (.N 129923019 5 (.N 129922975 12 .E .E) .E)) (.N 131528603 5 (.N 129923023 12 (.N 129923022 5 .E .E) .E) (.N 131528606 5 (.N 131528605 5 .E .E) .E))))))))) (.N 517928634 2 (.N 250475451 7 (.N 132048826 5 (.N 132020142 5 (.N 131921819 5 (.N 131790750 5 (.N 131790558 5 (.N 131528636 5 (.N 131528630 5 (.N 131528622 5 .E .E) (.N 131528634 5 .E .E)) (.N 131790318 5 (.N 131528638 12 .E .E) .E)) (.N 131790702 5 (.N 131790582 5 (.N 131790574 5 .E .E) (.N 131790586 5 .E .E)) (.N 131790749 5 (.N 131790747 5 .E .E) .E))) (.N 131790798 5 (.N 131790778 5 (.N 131790766 5 (.N 131790751 12 .E .E) (.N 131790774 5 .E .E)) (.N 131790782 12 (.N 131790780 5 .E .E) .E)) (.N 131847926 5 (.N 131847918 5 (.N 131847902 5 .E .E) .E) (.N 131848110 5 (.N 131847930 5 .E .E) .E)))) (.N 131922805 5 (.N 131921852 5 (.N 131921838 5 (.N 131921822 5 (.N 131921821 5 .E .E) (.N 131921823 12 .E .E)) (.N 131921850 5 (.N 131921846 5 .E .E) .E)) (.N 131922422 5 (.N 131922419 5 (.N 131921854 12 .E .E) (.N 131922421 5 .E .E)) (.N 131922803 5 (.N 131922423 12 .E .E) .E))) (.N 132020123 5 (.N 131922901 5 (.N 131922807 12 (.N 131922806 5 .E .E) (.N 131922899 5 .E .E)) (.N 131922903 12 (.N 131922902 5 .E .E) .E)) (.N 132020127 12 (.N 132020126 5 (.N 132020125 5 .E .E) .E) (.N 132020141 5 (.N 132020139 5 .E .E) .E))))) (.N 132037109 5 (.N 132036078 5 (.N 132020154 5 (.N 132020150 5 (.N 132020147 5 (.N 132020143 12 .E .E) (.N 132020149 5 .E .E)) (.N 132020153 5 (.N 132020151 12 .E .E) .E)) (.N 132020158 12 (.N 132020156 5 (.N 132020155 12 .E .E) (.N 132020157 12 .E .E)) (.N 132036059 5 (.N 132034038 5 .E .E) .E))) (.N 132036534 5 (.N 132036510 5 (.N 132036507 5 (.N 132036342 5 .E .E) (.N 132036509 5 .E .E)) (.N 132036526 5 (.N 132036511 12 .E .E) .E)) (.N 132036542 12 (.N 132036540 5 (.N 132036538 5 .E .E) .E) (.N 132037107 5 (.N 132036563 5 .E .E) .E)))) (.N 132044702 5 (.N 132038070 5 (.N 132037979 5 (.N 132037111 12 (.N 132037110 5 .E .E) (.N 132037878 5 .E .E)) (.N 132038010 5 (.N 132037998 5 .E .E) .E)) (.N 132038130 5 (.N 132038118 5 (.N 132038099 5 .E .E) .E) (.N 132044701 5 (.N 132044699 5 .E .E) .E))) (.N 132048795 5 (.N 132044730 5 (.N 132044718 5 (.N 132044703 12 .E .E) (.N 132044726 5 .E .E)) (.N 132044734 12 (.N 132044732 5 .E .E) .E)) (.N 132048799 12 (.N 132048798 5 (.N 132048797 5 .E .E) .E) (.N 132048822 5 (.N 132048814 5 .E .E) .E)))))) (.N 132052406 5 (.N 132051883 5 (.N 132051447 12 (.N 132051435 5 (.N 132051421 5 (.N 132048830 12 (.N 132048828 5 .E .E) (.N 132051419 5 .E .E)) (.N 132051423 12 (.N 132051422 5 .E .E) .E)) (.N 132051443 5 (.N 132051438 5 (.N 132051437 5 .E .E) (.N 132051439 12 .E .E)) (.N 132051446 5 (.N 132051445 5 .E .E) .E))) (.N 132051830 5 (.N 132051703 12 (.N 132051701 5 (.N 132051699 5 .E .E) (.N 132051702 5 .E .E)) (.N 132051829 5 (.N 132051827 5 .E .E) .E)) (.N 132051869 5 (.N 132051867 5 (.N 132051831 12 .E .E) .E) (.N 132051871 12 (.N 132051870 5 .E .E) .E)))) (.N 132051923 5 (.N 132051895 12 (.N 132051891 5 (.N 132051886 5 (.N 132051885 5 .E .E) (.N 132051887 12 .E .E)) (.N 132051894 5 (.N 132051893 5 .E .E) .E)) (.N 132051900 5 (.N 132051898 5 (.N 132051897 5 .E .E) (.N 132051899 12 .E .E)) (.N 132051902 12 (.N 132051901 12 .E .E) .E))) (.N 132051943 12 (.N 132051939 5 (.N 132051926 5 (.N 132051925 5 .E .E) (.N 132051927 12 .E .E)) (.N 132051942 5 (.N 132051941 5 .E .E) .E)) (.N 132052382 5 (.N 132052381 5 (.N 132052379 5 .E .E) .E) (.N 132052398 5 (.N 132052383 12 .E .E) .E))))) (.N 132052885 5 (.N 132052765 5 (.N 132052639 12 (.N 132052635 5 (.N 132052412 5 (.N 132052410 5 .E .E) (.N 132052414 12 .E .E)) (.N 132052638 5 (.N 132052637 5 .E .E) .E)) (.N 132052668 5 (.N 132052662 5 (.N 132052654 5 .E .E) (.N 132052666 5 .E .E)) (.N 132052763 5 (.N 132052670 12 .E .E) .E))) (.N 132052798 12 (.N 132052790 5 (.N 132052767 12 (.N 132052766 5 .E .E) (.N 132052782 5 .E .E)) (.N 132052796 5 (.N 132052794 5 .E .E) .E)) (.N 132052878 5 (.N 132052877 5 (.N 132052875 5 .E .E) .E) (.N 132052883 5 (.N 132052879 12 .E .E) .E)))) (.N 132052910 12 (.N 132052893 12 (.N 132052890 5 (.N 132052887 12 (.N 132052886 5 .E .E) (.N 132052889 5 .E .E)) (.N 132052892 5 (.N 132052891 12 .E .E) .E)) (.N 132052902 5 (.N 132052895 19 (.N 132052894 12 .E .E) .E) (.N 132052908 5 (.N 132052906 5 .E .E) .E))) (.N 132052926 19 (.N 132052920 5 (.N 132052916 5 (.N 132052914 5 .E .E) (.N 132052918 12 .E .E)) (.N 132052924 12 (.N 132052922 12 .E .E) .E)) (.N 196573918 4 (.N 196573917 4 (.N 196570845 4 .E .E) .E) (.N 250475447 7 (.N 196573919 11 .E .E) .E))))))) (.N 264089468 7 (.N 259846046 7 (.N 259771357 7 (.N 258862045 7 (.N 251109182 7 (.N 250998590 7 (.N 250475454 7 (.N 250475453 7 .E .E) (.N 250997725 7 .E .E)) (.N 251066267 7 (.N 250998685 7 .E .E) .E)) (.N 251261918 7 (.N 251256638 7 (.N 251116862 7 .E .E) (.N 251261886 7 .E .E)) (.N 251261934 7 (.N 251261927 7 .E .E) .E))) (.N 259648477 7 (.N 258964317 7 (.N 258962395 7 (.N 258960349 7 .E .E) (.N 258963899 7 .E .E)) (.N 258964441 7 (.N 258964379 7 .E .E) .E)) (.N 259717019 7 (.N 259650542 7 (.N 259650535 7 .E .E) .E) (.N 259746781 7 (.N 259743481 7 .E .E) .E)))) (.N 259777501 7 (.N 259774202 7 (.N 259772317 7 (.N 259772311 7 (.N 259772125 7 .E .E) (.N 259772315 7 .E .E)) (.N 259772319 14 (.N 259772318 7 .E .E) .E)) (.N 259776248 7 (.N 259776124 7 (.N 259776062 7 .E .E) (.N 259776155 7 .E .E)) (.N 259777499 7 (.N 259777495 7 .E .E) .E))) (.N 259845087 14 (.N 259845083 7 (.N 259777503 14 (.N 259777502 7 .E .E) (.N 259845079 7 .E .E)) (.N 259845086 7 (.N 259845085 7 .E .E) .E)) (.N 259846039 7 (.N 259845950 7 (.N 259845566 7 .E .E) .E) (.N 259846045 7 (.N 259846043 7 .E .E) .E))))) (.N 264068077 7 (.N 263843646 7 (.N 263057273 7 (.N 263057213 7 (.N 263057207 7 (.N 259846047 14 .E .E) (.N 263057211 7 .E .E)) (.N 263057261 7 (.N 263057214 7 .E .E) .E)) (.N 263581502 7 (.N 263580637 7 (.N 263057276 7 .E .E) (.N 263581405 7 .E .E)) (.N 263581597 7 (.N 263581564 7 .E .E) .E))) (.N 264040283 7 (.N 263845614 7 (.N 263844839 7 (.N 263843708 7 .E .E) (.N 263844846 7 .E .E)) (.N 264040254 7 (.N 263845806 7 .E .E) .E)) (.N 264040310 7 (.N 264040302 7 (.N 264040286 7 .E .E) .E) (.N 264040316 7 (.N 264040314 7 .E .E) .E)))) (.N 264074219 7 (.N 264073022 7 (.N 264073015 7 (.N 264072157 7 (.N 264072119 7 .E .E) (.N 264072685 7 .E .E)) (.N 264073021 7 (.N 264073019 7 .E .E) .E)) (.N 264073084 7 (.N 264073081 7 (.N 264073069 7 .E .E) .E) (.N 264074215 7 (.N 264073127 7 .E .E) .E))) (.N 264076021 7 (.N 264075757 7 (.N 264074222 7 (.N 264074221 7 .E .E) (.N 264074223 14 .E .E)) (.N 264075997 7 (.N 264075959 7 .E .E) .E)) (.N 264076237 7 (.N 264076199 7 (.N 264076141 7 .E .E) .E) (.N 264089406 7 (.N 264076261 7 .E .E) .E)))))) (.N 264105786 7 (.N 264103879 7 (.N 264102893 7 (.N 264102871 7 (.N 264102843 7 (.N 264097660 7 (.N 264097598 7 .E .E) (.N 264102839 7 .E .E)) (.N 264102846 7 (.N 264102845 7 .E .E) .E)) (.N 264102879 14 (.N 264102877 7 (.N 264102875 7 .E .E) (.N 264102878 7 .E .E)) (.N 264102891 7 (.N 264102887 7 .E .E) .E))) (.N 264103774 7 (.N 264103662 7 (.N 264102895 14 (.N 264102894 7 .E .E) (.N 264103406 7 .E .E)) (.N 264103771 7 (.N 264103742 7 .E .E) .E)) (.N 264103802 7 (.N 264103798 7 (.N 264103790 7 .E .E) .E) (.N 264103854 7 (.N 264103804 7 .E .E) .E)))) (.N 264104829 14 (.N 264104765 7 (.N 264103887 14 (.N 264103885 7 (.N 264103883 7 .E .E) (.N 264103886 7 .E .E)) (.N 264104763 7 (.N 264104759 7 .E .E) .E)) (.N 264104821 7 (.N 264104797 7 (.N 264104766 7 .E .E) (.N 264104813 7 .E .E)) (.N 264104828 7 (.N 264104825 7 .E .E) .E))) (.N 264105755 7 (.N 264105565 7 (.N 264105340 7 (.N 264105278 7 .E .E) (.N 264105534 7 .E .E)) (.N 264105751 7 (.N 264105596 7 .E .E) .E)) (.N 264105759 14 (.N 264105758 7 (.N 264105757 7 .E .E) .E) (.N 264105782 7 (.N 264105774 7 .E .E) .E))))) (.N 500950908 2 (.N 465006301 4 (.N 264105844 7 (.N 264105817 7 (.N 264105790 14 (.N 264105788 7 .E .E) (.N 264105805 7 .E .E)) (.N 264105836 7 (.N 264105820 7 .E .E) .E)) (.N 393147835 6 (.N 264105852 14 (.N 264105848 7 .E .E) (.N 393141691 6 .E .E)) (.N 393147838 6 (.N 393147837 6 .E .E) .E))) (.N 498849530 3 (.N 498849525 3 (.N 498824941 3 (.N 465399670 4 .E .E) (.N 498849518 3 .E .E)) (.N 498849527 10 (.N 498849526 3 .E .E) .E)) (.N 500950902 2 (.N 500950895 9 (.N 500950894 2 .E .E) .E) (.N 500950907 9 (.N 500950906 2 .E .E) .E)))) (.N 502523772 2 (.N 502132535 9 (.N 501997370 2 (.N 501995451 9 (.N 501995450 2 .E .E) (.N 501997180 2 .E .E)) (.N 502132534 2 (.N 501997371 9 .E .E) .E)) (.N 502233724 2 (.N 502218365 9 (.N 502218364 2 .E .E) .E) (.N 502513276 2 (.N 502233725 9 .E .E) .E))) (.N 506387947 6 (.N 502523855 9 (.N 502523837 9 (.N 502523836 2 .E .E) (.N 502523854 2 .E .E)) (.N 506387899 6 (.N 502523868 2 .E .E) .E)) (.N 517924790 2 (.N 517920698 2 (.N 517724090 2 .E .E) .E) (.N 517927799 9 (.N 517927798 2 .E .E) .E)))))))) (.N 829878107 5 (.N 528195196 2 (.N 527161275 9 (.N 519552310 2 (.N 519486962 2 (.N 519141113 3 (.N 519141102 3 (.N 517928882 2 (.N 517928758 2 .E .E) (.N 519141101 3 .E .E)) (.N 519141109 3 (.N 519141103 10 .E .E) .E)) (.N 519301081 3 (.N 519301070 2 (.N 519296954 2 .E .E) (.N 519301071 9 .E .E)) (.N 519434038 2 (.N 519301084 2 .E .E) .E))) (.N 519544634 2 (.N 519544250 2 (.N 519539639 7 (.N 519493562 2 .E .E) (.N 519542714 2 .E .E)) (.N 519544630 2 (.N 519544622 2 .E .E) .E)) (.N 519548404 2 (.N 519544638 9 (.N 519544636 2 .E .E) .E) (.N 519552248 2 (.N 519552124 2 .E .E) .E)))) (.N 519692078 2 (.N 519690158 2 (.N 519555002 2 (.N 519554990 2 (.N 519552496 2 .E .E) (.N 519554998 2 .E .E)) (.N 519555006 9 (.N 519555004 2 .E .E) .E)) (.N 519690174 9 (.N 519690170 2 (.N 519690166 2 .E .E) (.N 519690172 2 .E .E)) (.N 519691900 2 (.N 519691132 2 .E .E) .E))) (.N 526114426 2 (.N 519692094 9 (.N 519692090 2 (.N 519692086 2 .E .E) (.N 519692092 2 .E .E)) (.N 526114422 2 (.N 526114414 2 .E .E) .E)) (.N 526114546 2 (.N 526114522 2 (.N 526114428 2 .E .E) .E) (.N 527161274 2 (.N 526114552 2 .E .E) .E))))) (.N 528146042 2 (.N 528080508 2 (.N 527687292 2 (.N 527163128 2 (.N 527162811 9 (.N 527162810 2 .E .E) (.N 527163004 2 .E .E)) (.N 527163195 9 (.N 527163194 2 .E .E) .E)) (.N 527689692 2 (.N 527689678 2 (.N 527687416 2 .E .E) (.N 527689679 9 .E .E)) (.N 527691612 2 (.N 527691228 2 .E .E) .E))) (.N 528136154 2 (.N 528080620 2 (.N 528080572 2 (.N 528080566 2 .E .E) (.N 528080604 2 .E .E)) (.N 528080632 2 (.N 528080628 2 .E .E) .E)) (.N 528145370 2 (.N 528144314 2 (.N 528144238 2 .E .E) .E) (.N 528146038 2 (.N 528146030 2 .E .E) .E)))) (.N 528151514 2 (.N 528148431 9 (.N 528146168 2 (.N 528146138 2 (.N 528146044 2 .E .E) (.N 528146162 2 .E .E)) (.N 528148430 2 (.N 528146254 2 .E .E) .E)) (.N 528148443 9 (.N 528148442 2 (.N 528148438 2 .E .E) .E) (.N 528148446 9 (.N 528148444 2 .E .E) .E))) (.N 528152475 9 (.N 528152282 2 (.N 528151994 2 (.N 528151918 2 .E .E) (.N 528152042 2 .E .E)) (.N 528152474 2 (.N 528152398 2 .E .E) .E)) (.N 528178813 9 (.N 528178812 2 (.N 528152522 2 .E .E) .E) (.N 528178937 9 (.N 528178936 2 .E .E) .E)))))) (.N 528211192 2 (.N 528207604 2 (.N 528205786 2 (.N 528205750 2 (.N 528205690 2 (.N 528205678 2 (.N 528195320 2 .E .E) (.N 528205686 2 .E .E)) (.N 528205742 2 (.N 528205692 2 .E .E) .E)) (.N 528205774 2 (.N 528205756 2 (.N 528205754 2 .E .E) (.N 528205758 9 .E .E)) (.N 528205782 2 (.N 528205775 9 .E .E) .E))) (.N 528207484 2 (.N 528206812 2 (.N 528205788 2 (.N 528205787 9 .E .E) (.N 528205790 9 .E .E)) (.N 528207324 2 (.N 528206813 9 .E .E) .E)) (.N 528207580 2 (.N 528207548 2 (.N 528207542 2 .E .E) .E) (.N 528207596 2 (.N 528207581 9 .E .E) .E)))) (.N 528209526 2 (.N 528207770 2 (.N 528207759 9 (.N 528207708 2 (.N 528207608 2 .E .E) (.N 528207758 2 .E .E)) (.N 528207767 9 (.N 528207766 2 .E .E) .E)) (.N 528207774 9 (.N 528207772 2 (.N 528207771 9 .E .E) (.N 528207773 9 .E .E)) (.N 528209518 2 (.N 528207775 16 .E .E) .E))) (.N 528209656 2 (.N 528209626 2 (.N 528209532 2 (.N 528209530 2 .E .E) (.N 528209594 2 .E .E)) (.N 528209650 2 (.N 528209642 2 .E .E) .E)) (.N 528210680 2 (.N 528210556 2 (.N 528209658 9 .E .E) .E) (.N 528211130 2 (.N 528211068 2 .E .E) .E))))) (.N 786295670 1 (.N 528211640 2 (.N 528211564 2 (.N 528211516 2 (.N 528211510 2 (.N 528211502 2 .E .E) (.N 528211514 2 .E .E)) (.N 528211548 2 (.N 528211518 9 .E .E) .E)) (.N 528211610 2 (.N 528211576 2 (.N 528211572 2 .E .E) (.N 528211580 9 .E .E)) (.N 528211634 2 (.N 528211611 9 .E .E) .E))) (.N 729533915 5 (.N 528211704 9 (.N 528211688 2 (.N 528211672 2 .E .E) (.N 528211696 2 .E .E)) (.N 586014391 7 (.N 586013623 7 .E .E) .E)) (.N 769570746 2 (.N 769374062 2 (.N 729533918 5 .E .E) .E) (.N 786283382 1 (.N 769570747 9 .E .E) .E)))) (.N 796441463 8 (.N 786381690 1 (.N 786295676 1 (.N 786295674 1 (.N 786295671 8 .E .E) (.N 786295675 8 .E .E)) (.N 786381686 1 (.N 786295677 8 .E .E) .E)) (.N 790064885 4 (.N 790064861 4 (.N 786381692 1 .E .E) .E) (.N 796441462 1 (.N 794545627 5 .E .E) .E))) (.N 796644330 1 (.N 796577243 5 (.N 796441468 1 (.N 796441466 1 .E .E) (.N 796521452 1 .E .E)) (.N 796642715 5 (.N 796640731 5 .E .E) .E)) (.N 798965370 1 (.N 798965366 1 (.N 798965228 1 .E .E) .E) (.N 829877723 5 (.N 798965372 1 .E .E) .E))))))) (.N 1037016893 6 (.N 1003462459 6 (.N 935131638 6 (.N 931903354 2 (.N 922196924 1 (.N 921557943 7 (.N 901637870 3 (.N 901637869 3 .E .E) (.N 901637871 10 .E .E)) (.N 922196918 1 (.N 921656285 7 .E .E) .E)) (.N 930061757 6 (.N 930012603 6 (.N 922204598 1 .E .E) (.N 930061755 6 .E .E)) (.N 931903342 2 (.N 930061758 6 .E .E) .E))) (.N 934247597 3 (.N 934143725 3 (.N 933183098 1 (.N 933183094 1 .E .E) (.N 933183100 1 .E .E)) (.N 934239917 3 (.N 934237934 3 .E .E) .E)) (.N 935091646 6 (.N 935091645 6 (.N 935091643 6 .E .E) .E) (.N 935131636 1 (.N 935131510 1 .E .E) .E)))) (.N 997699054 5 (.N 936353597 6 (.N 935193077 6 (.N 935191277 3 (.N 935159533 3 .E .E) (.N 935192269 3 .E .E)) (.N 936353595 6 (.N 936353526 6 .E .E) .E)) (.N 987689846 1 (.N 951809773 3 (.N 936353598 6 .E .E) (.N 951809965 3 .E .E)) (.N 997649883 5 (.N 987689847 8 .E .E) .E))) (.N 1001901789 4 (.N 1000291958 1 (.N 997969374 6 (.N 997969371 6 .E .E) (.N 997973211 6 .E .E)) (.N 1000291964 1 (.N 1000291962 1 .E .E) .E)) (.N 1001901814 4 (.N 1001901791 11 (.N 1001901790 4 .E .E) .E) (.N 1002822589 7 (.N 1002822583 7 .E .E) .E))))) (.N 1004436729 4 (.N 1003994710 1 (.N 1003961978 1 (.N 1003942774 1 (.N 1003462462 6 (.N 1003462461 6 .E .E) (.N 1003928438 1 .E .E)) (.N 1003961974 1 (.N 1003944566 1 .E .E) .E)) (.N 1003990870 1 (.N 1003989878 1 (.N 1003961980 1 .E .E) (.N 1003989879 8 .E .E)) (.N 1003993718 1 (.N 1003990902 4 .E .E) .E))) (.N 1004420726 1 (.N 1004416734 4 (.N 1004265070 4 (.N 1003994742 4 .E .E) (.N 1004416733 4 .E .E)) (.N 1004419958 1 (.N 1004416735 11 .E .E) .E)) (.N 1004436602 1 (.N 1004420732 1 (.N 1004420730 1 .E .E) .E) (.N 1004436728 1 (.N 1004436667 6 .E .E) .E)))) (.N 1005047710 4 (.N 1005026553 4 (.N 1004466550 1 (.N 1004436731 11 (.N 1004436730 6 .E .E) (.N 1004450678 1 .E .E)) (.N 1004467450 4 (.N 1004467046 1 .E .E) .E)) (.N 1005047674 4 (.N 1005047673 4 (.N 1005047545 4 .E .E) .E) (.N 1005047709 4 (.N 1005047675 11 .E .E) .E))) (.N 1035855597 4 (.N 1012775894 1 (.N 1005047737 4 (.N 1005047711 11 .E .E) (.N 1012775798 1 .E .E)) (.N 1035849581 4 (.N 1030715835 6 .E .E) .E)) (.N 1035857517 4 (.N 1035855599 11 (.N 1035855598 4 .E .E) .E) (.N 1037016891 6 (.N 1035857765 4 .E .E) .E)))))) (.N 1054322550 4 (.N 1039081278 6 (.N 1038851899 6 (.N 1038602142 4 (.N 1038282219 5 (.N 1038282203 5 (.N 1037016894 6 .E .E) (.N 1038282206 5 .E .E)) (.N 1038602141 4 (.N 1038282227 5 .E .E) .E)) (.N 1038835131 6 (.N 1038602163 5 (.N 1038602143 11 .E .E) (.N 1038602169 4 .E .E)) (.N 1038843195 6 (.N 1038842299 6 .E .E) .E))) (.N 1038973925 4 (.N 1038866347 6 (.N 1038851902 6 (.N 1038851901 6 .E .E) (.N 1038865851 6 .E .E)) (.N 1038868267 6 (.N 1038867771 6 .E .E) .E)) (.N 1039080891 6 (.N 1039079279 9 (.N 1039079278 2 .E .E) .E) (.N 1039081277 6 (.N 1039081275 6 .E .E) .E)))) (.N 1039104497 4 (.N 1039089276 6 (.N 1039089261 4 (.N 1039089213 6 (.N 1039088501 4 .E .E) (.N 1039089245 4 .E .E)) (.N 1039089273 4 (.N 1039089269 4 .E .E) .E)) (.N 1039104187 6 (.N 1039096251 6 (.N 1039089277 11 .E .E) (.N 1039096809 4 .E .E)) (.N 1039104435 6 (.N 1039104249 4 .E .E) .E))) (.N 1039380345 4 (.N 1039110009 4 (.N 1039104993 4 (.N 1039104621 4 .E .E) (.N 1039109997 4 .E .E)) (.N 1039380333 4 (.N 1039110012 4 .E .E) .E)) (.N 1039384181 4 (.N 1039383801 4 (.N 1039380348 4 .E .E) .E) (.N 1052228829 4 (.N 1039384188 4 .E .E) .E))))) (.N 1056357874 4 (.N 1056292509 4 (.N 1055379359 11 (.N 1055374833 4 (.N 1054326390 4 (.N 1054325622 4 .E .E) (.N 1055374585 4 .E .E)) (.N 1055379358 4 (.N 1055379357 4 .E .E) .E)) (.N 1056272309 4 (.N 1055382457 4 (.N 1055379385 4 .E .E) (.N 1055383225 4 .E .E)) (.N 1056292061 4 (.N 1056288477 4 .E .E) .E))) (.N 1056303989 4 (.N 1056296886 4 (.N 1056296862 4 (.N 1056296861 4 .E .E) (.N 1056296863 11 .E .E)) (.N 1056303837 4 (.N 1056296892 4 .E .E) .E)) (.N 1056304950 4 (.N 1056304797 4 (.N 1056304085 4 .E .E) .E) (.N 1056357626 4 (.N 1056305045 4 .E .E) .E)))) (.N 1056415542 4 (.N 1056411574 4 (.N 1056411549 4 (.N 1056411357 4 (.N 1056390393 4 .E .E) (.N 1056411516 4 .E .E)) (.N 1056411551 11 (.N 1056411550 4 .E .E) .E)) (.N 1056415162 4 (.N 1056413626 4 (.N 1056411580 4 .E .E) .E) (.N 1056415534 4 (.N 1056415518 4 .E .E) .E))) (.N 1056423005 4 (.N 1056419037 4 (.N 1056415548 4 (.N 1056415546 4 .E .E) (.N 1056415550 11 .E .E)) (.N 1056422137 4 (.N 1056419316 4 .E .E) .E)) (.N 1056423160 4 (.N 1056423129 4 (.N 1056423036 4 .E .E) .E) (.N 1056423408 4 (.N 1056423222 4 .E .E) .E)))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem check_bst6D6 :
    checkAll 5 7 24 1073741824 (fun m => ok1K6 m 6) bst6D6 bst6D6 = true := by
  decide +kernel

theorem upper_k6_D6 : ∀ w : List Bool, Admissible 6 6 w → 7 * w.count true ≤ 5 * w.length + 24 :=
  affine_bound_of_bst_k6 (by decide) (by decide) (by decide) bst6D6 (by decide +kernel) check_bst6D6

/-! ### 3. Periodic Witnesses & Complete Exact Ladder `β₆(1..6)` -/

def resK6D1 : List Nat := [0, 1, 2, 3, 4]  -- period 6, density 5/6
def resK6D2 : List Nat := [0, 1, 2, 3]     -- period 5, density 4/5 (valid through D = 4)
def resK6D5 : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25]  -- period 30, density 22/30 = 11/15 (Roth escape!)
def resK6D6 : List Nat := [0, 1, 2, 3, 4]  -- period 7, density 5/7
def resK6D7 : List Nat := [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 40, 42, 43, 44, 45, 46]  -- period 50, density 34/50 = 17/25 (new D=7 Roth escape!)

theorem density_k6_D1 : IsDensity 6 1 5 6 :=
  of_finite_bounds (lowerError := 0) (by decide) upper_k6_D1
    (periodic_lower_k6 (D := 1) (P := 6) (p := 5) (q := 6) (res := resK6D1)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem density_k6_D2_to_D4 {D : Nat} (lo : 2 ≤ D) (hi : D ≤ 4) : IsDensity 6 D 4 5 :=
  of_finite_bounds (lowerError := 0) (by decide)
    (fun w hw => upper_k6_D2 w (admissible_smaller_cutoff hw lo))
    (fun n => by
      obtain ⟨w, hl, ha, hc⟩ := periodic_lower_k6 (D := 4) (P := 5) (p := 4) (q := 5) (res := resK6D2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) n
      exact ⟨w, hl, admissible_smaller_cutoff ha hi, hc⟩)

set_option maxRecDepth 80000 in
private theorem resK6D5_free : ∀ a : Fin 30, ∀ d : Fin 5,
    ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % 30 ∈ resK6D5 := by decide +kernel

theorem density_k6_D5 : IsDensity 6 5 11 15 :=
  of_finite_bounds (lowerError := 0) (by decide) upper_k6_D5
    (periodic_lower_k6 (D := 5) (P := 30) (p := 11) (q := 15) (res := resK6D5)
      (by decide) (by decide) (by decide) (by decide) resK6D5_free (by decide) (by decide +kernel))

set_option maxRecDepth 80000 in
private theorem resK6D6_free : ∀ a : Fin 7, ∀ d : Fin 6,
    ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % 7 ∈ resK6D6 := by decide +kernel

theorem density_k6_D6 : IsDensity 6 6 5 7 :=
  of_finite_bounds (lowerError := 0) (by decide) upper_k6_D6
    (periodic_lower_k6 (D := 6) (P := 7) (p := 5) (q := 7) (res := resK6D6)
      (by decide) (by decide) (by decide) (by decide) resK6D6_free (by decide) (by decide +kernel))

/-- Explicit step-6 6-AP inside the maximizing period-30 word for `k = 6, D = 5`. -/
theorem resK6D5_has_step6_ap : ∀ i : Fin 6, (0 + i.val * 6) % 30 ∈ resK6D5 := by decide +kernel

/-- Globally 6-AP-free cyclic sets in `Z_P` for `P = 6` have size `≤ 4` (step 2 forbids any full mod-2 coset). -/
theorem cap6_Z6_le_4 (A : List Nat) (hnod : A.Nodup) (hlt : ∀ x ∈ A, x < 6)
    (hfree : ∀ a : Nat, ∀ d : Nat, 0 < d → d < 6 → ¬ ∀ i : Fin 6, (a + i.val * d) % 6 ∈ A) :
    7 * A.length ≤ 5 * 6 := by
  have heven : ¬ (0 ∈ A ∧ 2 ∈ A ∧ 4 ∈ A) := by
    rintro ⟨h0, h2, h4⟩
    apply hfree 0 2 (by decide) (by decide)
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp [h0, h2, h4]
  have hodd : ¬ (1 ∈ A ∧ 3 ∈ A ∧ 5 ∈ A) := by
    rintro ⟨h1, h3, h5⟩
    apply hfree 1 2 (by decide) (by decide)
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp [h1, h3, h5]
  -- Count elements via membership in [0,1,2,3,4,5]:
  have hnod_le : ∀ (U L : List Nat), L.Nodup → (∀ x ∈ L, x ∈ U) → L.length ≤ U.length := by
    intro U L
    induction L generalizing U with
    | nil => intro _ _; exact Nat.zero_le _
    | cons a ls ih =>
      intro hLn hLm
      obtain ⟨han, hln⟩ := List.nodup_cons.mp hLn
      have haU : a ∈ U := hLm a (List.mem_cons_self ..)
      have hsub' : ∀ x ∈ ls, x ∈ U.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => han (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hLm x (List.mem_cons_of_mem _ hx))
      have ih' := ih (U.erase a) hln hsub'
      have her : (U.erase a).length = U.length - 1 := List.length_erase_of_mem haU
      have hpos : 0 < U.length := List.length_pos_of_mem haU
      simp only [List.length_cons]; omega
  have hsub : A.length ≤ ([0, 1, 2, 3, 4, 5].filter (fun x => A.contains x)).length := by
    apply hnod_le _ A hnod
    intro x hx
    rw [List.mem_filter]
    refine ⟨?_, List.contains_iff_mem.mpr hx⟩
    have := hlt x hx; simp; omega
  have hflt : ([0, 1, 2, 3, 4, 5].filter (fun x => A.contains x)).length ≤ 4 := by
    simp only [List.filter_cons, List.filter_nil]
    cases h0 : A.contains 0 <;> cases h1 : A.contains 1 <;> cases h2 : A.contains 2 <;>
      cases h3 : A.contains 3 <;> cases h4 : A.contains 4 <;> cases h5 : A.contains 5
    all_goals first
      | decide
      | (exfalso; exact heven ⟨List.contains_iff_mem.mp h0, List.contains_iff_mem.mp h2, List.contains_iff_mem.mp h4⟩)
      | (exfalso; exact hodd ⟨List.contains_iff_mem.mp h1, List.contains_iff_mem.mp h3, List.contains_iff_mem.mp h5⟩)
  omega

/-- **Unconditional All-Period Globally 6-AP-Free Cyclic Optimum (`max_{P ≥ 6} |A|/P ≤ 5/7`)**:
    Every globally 6-AP-free cyclic set `A ⊆ Z_P` with `P ≥ 6` has density `≤ 5/7` (attained at `P = 7`). -/
theorem max_cyclic_density_k6_ge_6 {P : Nat} (hP : 6 ≤ P) (A : List Nat)
    (hnod : A.Nodup) (hlt : ∀ x ∈ A, x < P)
    (hfree : ∀ a : Nat, ∀ d : Nat, 0 < d → d < P → ¬ ∀ i : Fin 6, (a + i.val * d) % P ∈ A) :
    7 * A.length ≤ 5 * P := by
  by_cases h6 : P = 6
  · subst h6; exact cap6_Z6_le_4 A hnod hlt hfree
  · have hge7 : 7 ≤ P := by omega
    have hword (n : Nat) : Admissible 6 6 (periodicWord A P n) := by
      intro a d hd hD allIn
      apply hfree (a % P) d hd (by omega)
      intro i
      have hit := (periodic_at.mp (allIn i)).2
      simpa only [Nat.mod_add_mod] using hit
    have hcnt := count_periods hnod hlt 25
    have hub := upper_k6_D6 (periodicWord A P (25 * P)) (hword (25 * P))
    have hlen : (periodicWord A P (25 * P)).length = 25 * P := by
      simp [periodicWord]
    rw [hcnt, hlen] at hub; omega

/-- Exact Roth-escape margin at `k = 6, D = 5`: `11/15 - 5/7 = 2/105`. -/
theorem k6_d5_roth_escape_margin : (11 / 15 : Rat) - 5 / 7 = 2 / 105 := by decide +kernel

/-- **COMPLETE UNCONDITIONAL HIGHER-k ROTH ESCAPE THEOREM (`k = 6, D = 5`)** -/
theorem k6_d5_roth_escape :
    IsDensity 6 5 11 15 ∧ IsDensity 6 6 5 7 ∧
    (∀ i : Fin 6, (0 + i.val * 6) % 30 ∈ resK6D5) ∧
    ((11 / 15 : Rat) - 5 / 7 = 2 / 105) ∧
    (∀ P, 6 ≤ P → ∀ A : List Nat, A.Nodup → (∀ x ∈ A, x < P) →
      (∀ a d, 0 < d → d < P → ¬ ∀ i : Fin 6, (a + i.val * d) % P ∈ A) →
      7 * A.length ≤ 5 * P) :=
  ⟨density_k6_D5, density_k6_D6, resK6D5_has_step6_ap, k6_d5_roth_escape_margin,
   fun _ hP A hnod hlt hfree => max_cyclic_density_k6_ge_6 hP A hnod hlt hfree⟩

/-! ### 4. Brand-New `k = 6, D = 7` Hidden Period-50 Roth Escape Witness (`17/25 = 0.68 > 2/3`) -/

set_option maxRecDepth 120000 in
private theorem resK6D7_free : ∀ a : Fin 50, ∀ d : Fin 7,
    ¬ ∀ i : Fin 6, (a.val + i.val * (d.val + 1)) % 50 ∈ resK6D7 := by decide +kernel

theorem k6_d7_period50_lower : ∀ n : Nat, ∃ w : List Bool,
    w.length = n ∧ Admissible 6 7 w ∧ 17 * n ≤ 25 * w.count true :=
  periodic_lower_k6 (D := 7) (P := 50) (p := 17) (q := 25) (res := resK6D7)
    (by decide) (by decide) (by decide) (by decide) resK6D7_free (by decide) (by decide +kernel)

theorem resK6D7_has_step8_ap : ∀ i : Fin 6, (2 + i.val * 8) % 50 ∈ resK6D7 := by decide +kernel

theorem k6_d7_escape_beats_two_thirds : (17 / 25 : Rat) - 2 / 3 = 1 / 75 := by decide +kernel

end K6RothEscape
