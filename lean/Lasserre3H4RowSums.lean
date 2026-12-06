/-
  Lasserre3H4RowSums.lean — Elementary Sum-Reordering Lemmas, C_6 Permutation Cancellation,
  Pointwise `deltaW` Bounds (Sizes ≤ 5), and Universal N-Independent Row-Sum Bounds
  for Order-3 Lasserre on H_4(N).

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.
-/

import Lasserre3H4BarrierMain

set_option autoImplicit false

namespace Lasserre3H4

/-! ## Section 1: Elementary Sum-Reordering & Order-Free 4-AP Counting Helpers -/

theorem bInt_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    bInt P ≤ bInt Q := by
  by_cases hp : P
  · rw [bInt_pos hp, bInt_pos (h hp)]; omega
  · rw [bInt_neg hp]; exact bInt_nonneg Q

theorem bInt_or_le (P Q : Prop) [Decidable P] [Decidable Q] :
    bInt (P ∨ Q) ≤ bInt P + bInt Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [bInt, hp, hq]

theorem sumRange_lt_eq {N b : Nat} (hb : b ≤ N) (g : Nat → Int) :
    sumRange N (fun a => if a < b then g a else 0) = sumRange b g := by
  induction N with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; rfl
  | succ n ih =>
    simp only [sumRange]
    by_cases hbn : b ≤ n
    · rw [ih hbn, ite_eq_right (by omega : ¬ (n < b)), Int.add_zero]
    · have heq : b = n + 1 := by omega
      subst heq
      rw [ite_eq_left (Nat.lt_succ_self n)]
      congr 1
      exact sumRange_congr (fun i hi => ite_eq_left (Nat.lt_succ_of_lt hi))

theorem sumRange_swap_sumRange (M N : Nat) (f : Nat → Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
    sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero => simp only [sumRange]; symm; exact sumRange_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumRange, ih, ← sumRange_add_fn]

theorem sumPairs_fixOne_le {N u : Nat} {g : Nat → Int} (hg : ∀ w, w < N → 0 ≤ g w) :
    sumPairs N (fun a b => (if a = u then g b else 0) + (if b = u then g a else 0)) ≤
    sumRange N g := by
  rw [sumPairs_add_fn]
  unfold sumPairs
  dsimp only
  have h1 : sumRange N (fun b => sumRange b (fun a => if a = u then g b else 0)) ≤
      sumRange N (fun b => if u < b then g b else 0) := by
    apply sumRange_le; intro b hb
    by_cases hub : u < b
    · rw [ite_eq_left hub, sumRange_single hub]; exact Int.le_refl _
    · rw [ite_eq_right hub]
      have hz : sumRange b (fun a => if a = u then g b else 0) = 0 :=
        sumRange_eq_zero (fun a ha => ite_eq_right (by omega))
      rw [hz]; exact Int.le_refl 0
  have h2 : sumRange N (fun b => sumRange b (fun a => if b = u then g a else 0)) =
      if u < N then sumRange u g else 0 := by
    have hc : ∀ b, b < N →
        sumRange b (fun a => if b = u then g a else 0) = if b = u then sumRange b g else 0 := by
      intro b _
      by_cases hbu : b = u
      · subst hbu; rw [ite_eq_left rfl]; exact sumRange_congr (fun _ _ => ite_eq_left rfl)
      · rw [ite_eq_right hbu]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hbu)
    rw [sumRange_congr hc]
    by_cases huN : u < N
    · rw [ite_eq_left huN, sumRange_single huN]
    · rw [ite_eq_right huN]
      exact sumRange_eq_zero (fun b hb => ite_eq_right (by omega))
  have h2le : (if u < N then sumRange u g else 0) ≤ sumRange N (fun w => if w < u then g w else 0) := by
    by_cases huN : u < N
    · rw [ite_eq_left huN, sumRange_lt_eq (Nat.le_of_lt huN)]; exact Int.le_refl _
    · rw [ite_eq_right huN]
      exact sumRange_nonneg (fun w hw => by by_cases hwu : w < u <;> simp [hwu, hg w hw])
  have hsum : sumRange N (fun w => if u < w then g w else 0) +
      sumRange N (fun w => if w < u then g w else 0) ≤ sumRange N g := by
    rw [← sumRange_add_fn]
    apply sumRange_le; intro w hw
    have hgw := hg w hw
    by_cases h1w : u < w
    · rw [ite_eq_left h1w, ite_eq_right (by omega)]; omega
    · by_cases h2w : w < u
      · rw [ite_eq_right h1w, ite_eq_left h2w]; omega
      · rw [ite_eq_right h1w, ite_eq_right h2w]; omega
  omega

theorem sumTriples_fixOne_le {N u : Nat} {g : Nat → Nat → Int}
    (hg : ∀ p q, p < q → q < N → 0 ≤ g p q) :
    sumTriples N (fun x y z =>
      (if x = u then g y z else 0) + (if y = u then g x z else 0) + (if z = u then g x y else 0)) ≤
    sumPairs N g := by
  rw [sumTriples_add_fn, sumTriples_add_fn]
  have t1 : sumTriples N (fun x y z => if x = u then g y z else 0) =
      sumPairs N (fun y z => if u < y then g y z else 0) := by
    unfold sumTriples sumPairs
    apply sumRange_congr; intro z _
    apply sumRange_congr; intro y _
    dsimp only
    by_cases huy : u < y
    · rw [ite_eq_left huy, sumRange_single huy]
    · rw [ite_eq_right huy]; exact sumRange_eq_zero (fun x hx => ite_eq_right (by omega))
  have t2 : sumTriples N (fun x y z => if y = u then g x z else 0) =
      sumPairs N (fun x z => if x < u ∧ u < z then g x z else 0) := by
    unfold sumTriples sumPairs
    apply sumRange_congr; intro z hz
    have hc : ∀ y, y < z →
        sumRange y (fun x => if y = u then g x z else 0) = if y = u then sumRange y (fun x => g x z) else 0 := by
      intro y _
      by_cases hyu : y = u
      · subst hyu; rw [ite_eq_left rfl]; exact sumRange_congr (fun _ _ => ite_eq_left rfl)
      · rw [ite_eq_right hyu]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hyu)
    rw [sumRange_congr hc]
    by_cases huz : u < z
    · rw [sumRange_single huz]
      have hcon : sumRange z (fun x => if x < u ∧ u < z then g x z else 0) =
          sumRange z (fun x => if x < u then g x z else 0) :=
        sumRange_congr (fun x _ => by simp [huz])
      rw [hcon, sumRange_lt_eq (Nat.le_of_lt huz)]
    · rw [sumRange_eq_zero (fun y hy => ite_eq_right (by omega))]
      symm; exact sumRange_eq_zero (fun x _ => ite_eq_right (by omega))
  have t3 : sumTriples N (fun x y z => if z = u then g x y else 0) =
      sumPairs N (fun x y => if y < u ∧ u < N then g x y else 0) := by
    unfold sumTriples sumPairs
    have hc : ∀ z, z < N →
        sumRange z (fun y => sumRange y (fun x => if z = u then g x y else 0)) =
        if z = u then sumRange z (fun y => sumRange y (fun x => g x y)) else 0 := by
      intro z _
      by_cases hzu : z = u
      · subst hzu; rw [ite_eq_left rfl]
        exact sumRange_congr (fun _ _ => sumRange_congr (fun _ _ => ite_eq_left rfl))
      · rw [ite_eq_right hzu]
        exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => ite_eq_right hzu))
    rw [sumRange_congr hc]
    by_cases huN : u < N
    · rw [sumRange_single huN]
      have hcon : sumRange N (fun y => sumRange y (fun x => if y < u ∧ u < N then g x y else 0)) =
          sumRange N (fun y => if y < u then sumRange y (fun x => g x y) else 0) := by
        apply sumRange_congr; intro y _
        by_cases hyu : y < u
        · rw [ite_eq_left hyu]; exact sumRange_congr (fun _ _ => ite_eq_left ⟨hyu, huN⟩)
        · rw [ite_eq_right hyu]; exact sumRange_eq_zero (fun _ _ => ite_eq_right (by omega))
      rw [hcon, sumRange_lt_eq (Nat.le_of_lt huN)]
    · rw [sumRange_eq_zero (fun z hz => ite_eq_right (by omega))]
      symm; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => ite_eq_right (by omega)))
  rw [t1, t2, t3, ← sumPairs_add_fn, ← sumPairs_add_fn]
  apply sumPairs_le; intro p q hpq hq
  have hgpq := hg p q hpq hq
  by_cases c1 : u < p
  · rw [ite_eq_left c1, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · by_cases c2 : p < u ∧ u < q
    · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega)]; omega
    · by_cases c3 : q < u ∧ u < N
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]; omega
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]; omega

theorem sumTriples_fixTwo_le {N p q : Nat} (hpq : p < q) {g : Nat → Int}
    (hg : ∀ w, w < N → 0 ≤ g w) :
    sumTriples N (fun x y z =>
      (if x = p ∧ y = q then g z else 0) +
      (if x = p ∧ z = q then g y else 0) +
      (if y = p ∧ z = q then g x else 0)) ≤
    sumRange N g := by
  have hstep : sumTriples N (fun x y z =>
      (if x = p ∧ y = q then g z else 0) +
      (if x = p ∧ z = q then g y else 0) +
      (if y = p ∧ z = q then g x else 0)) ≤
      sumTriples N (fun x y z =>
        (if x = p then (if y = q then g z else if z = q then g y else 0) else 0) +
        (if y = p then (if z = q then g x else 0) else 0) +
        (if z = p then (0 : Int) else 0)) := by
    apply sumTriples_le; intro x y z hxy hyz hz
    by_cases hx : x = p
    · by_cases hy : y = q
      · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left hx, ite_eq_left hy, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · by_cases hzq : z = q
        · rw [ite_eq_right (by omega), ite_eq_left ⟨hx, hzq⟩, ite_eq_right (by omega),
              ite_eq_left hx, ite_eq_right hy, ite_eq_left hzq, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left hx, ite_eq_right hy, ite_eq_right hzq, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · by_cases hyp : y = p
      · by_cases hzq : z = q
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hyp, hzq⟩,
              ite_eq_right hx, ite_eq_left hyp, ite_eq_left hzq, ite_eq_right (by omega)]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right hx, ite_eq_left hyp, ite_eq_right hzq, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right hx, ite_eq_right hyp]
        split <;> omega
  have h2 := sumTriples_fixOne_le (N := N) (u := p)
    (g := fun a b => (if a = q then g b else 0) + (if b = q then g a else 0))
    (fun a b hab hb => by
      have ha := hg a (Nat.lt_trans hab hb); have hb' := hg b hb
      split <;> split <;> omega)
  have hmid : sumTriples N (fun x y z =>
        (if x = p then (if y = q then g z else if z = q then g y else 0) else 0) +
        (if y = p then (if z = q then g x else 0) else 0) +
        (if z = p then (0 : Int) else 0)) ≤
      sumTriples N (fun x y z =>
        (if x = p then (if y = q then g z else 0) + (if z = q then g y else 0) else 0) +
        (if y = p then (if x = q then g z else 0) + (if z = q then g x else 0) else 0) +
        (if z = p then (if x = q then g y else 0) + (if y = q then g x else 0) else 0)) := by
    apply sumTriples_le; intro x y z hxy hyz hz
    have hgx := hg x (Nat.lt_trans (Nat.lt_trans hxy hyz) hz)
    have hgy := hg y (Nat.lt_trans hyz hz)
    have hgz := hg z hz
    by_cases hx : x = p
    · by_cases hy : y = q
      · simp [hx, hy]; omega
      · by_cases hzq : z = q
        · simp [hx, hy, hzq]; omega
        · simp [hx, hy, hzq]; omega
    · by_cases hyp : y = p
      · by_cases hxq : x = q
        · by_cases hzq : z = q <;> simp [hyp, hxq, hzq] <;> omega
        · by_cases hzq : z = q <;> simp [hyp, hxq, hzq] <;> omega
      · by_cases hzp : z = p
        · by_cases hxq : x = q <;> by_cases hyq : y = q <;> simp [hx, hyp, hzp, hxq, hyq] <;> omega
        · simp [hx, hyp, hzp]
  have h3 := sumPairs_fixOne_le (N := N) (u := q) hg
  omega

theorem sumTriples_split12_le {N : Nat} {f : Nat → Nat → Nat → Int}
    (hf : ∀ w p q, w < N → p < q → q < N → 0 ≤ f w p q) :
    sumTriples N (fun x y z => f x y z + f y x z + f z x y) ≤
    sumRange N (fun w => sumPairs N (fun p q => f w p q)) := by
  have h1 : sumRange N (fun w => sumPairs N (fun p q => if w < p then f w p q else 0)) =
      sumTriples N (fun x y z => f x y z) := by
    rw [← sumPairs_swap_sumRange]
    unfold sumPairs sumTriples
    apply sumRange_congr; intro q hq
    apply sumRange_congr; intro p hp
    exact sumRange_lt_eq (Nat.le_of_lt (Nat.lt_trans hp hq)) (fun w => f w p q)
  have h2 : sumRange N (fun w => sumPairs N (fun p q => if p < w ∧ w < q then f w p q else 0)) =
      sumTriples N (fun x y z => f y x z) := by
    unfold sumPairs sumTriples
    rw [sumRange_swap_sumRange]
    apply sumRange_congr; intro q hq
    have hc : ∀ w, w < N →
        sumRange q (fun p => if p < w ∧ w < q then f w p q else 0) =
        if w < q then sumRange w (fun p => f w p q) else 0 := by
      intro w _
      by_cases hwq : w < q
      · rw [ite_eq_left hwq]
        have hcon : sumRange q (fun p => if p < w ∧ w < q then f w p q else 0) =
            sumRange q (fun p => if p < w then f w p q else 0) :=
          sumRange_congr (fun p _ => by simp [hwq])
        rw [hcon, sumRange_lt_eq (Nat.le_of_lt hwq)]
      · rw [ite_eq_right hwq]
        exact sumRange_eq_zero (fun p _ => ite_eq_right (by omega))
    rw [sumRange_congr hc, sumRange_lt_eq (Nat.le_of_lt hq)]
  have h3 : sumRange N (fun w => sumPairs N (fun p q => if q < w then f w p q else 0)) =
      sumTriples N (fun x y z => f z x y) := by
    unfold sumPairs sumTriples
    apply sumRange_congr; intro w hw
    have hc : ∀ q, q < N →
        sumRange q (fun p => if q < w then f w p q else 0) =
        if q < w then sumRange q (fun p => f w p q) else 0 := by
      intro q _
      by_cases hqw : q < w
      · rw [ite_eq_left hqw]; exact sumRange_congr (fun _ _ => ite_eq_left hqw)
      · rw [ite_eq_right hqw]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hqw)
    rw [sumRange_congr hc, sumRange_lt_eq (Nat.le_of_lt hw)]
  rw [sumTriples_add_fn, sumTriples_add_fn, ← h1, ← h2, ← h3, ← sumRange_add_fn, ← sumRange_add_fn]
  apply sumRange_le; intro w hw
  rw [← sumPairs_add_fn, ← sumPairs_add_fn]
  apply sumPairs_le; intro p q hpq hq
  have hfw := hf w p q hw hpq hq
  by_cases c1 : w < p
  · rw [ite_eq_left c1, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · by_cases c2 : p < w ∧ w < q
    · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega)]; omega
    · by_cases c3 : q < w
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]; omega
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]; omega

theorem sumRange_sumRange_symm_eq (N : Nat) (g : Nat → Nat → Int) :
    sumRange N (fun u => sumRange N (fun v => if u < v then g u v else if v < u then g v u else 0)) =
    2 * sumPairs N g := by
  have hs : ∀ u v : Nat,
      (if u < v then g u v else if v < u then g v u else 0) =
      (if u < v then g u v else 0) + (if v < u then g v u else 0) := by
    intro u v
    by_cases h1 : u < v
    · have h2 : ¬ (v < u) := by omega
      simp [h1, h2]
    · by_cases h2 : v < u
      · simp [h1, h2]
      · simp [h1, h2]
  rw [sumRange_congr (fun u _ => sumRange_congr (fun v _ => hs u v)),
      sumRange_congr (fun u _ => sumRange_add_fn N _ _), sumRange_add_fn]
  have e1 : sumRange N (fun u => sumRange N (fun v => if u < v then g u v else 0)) = sumPairs N g := by
    rw [sumRange_swap_sumRange]
    unfold sumPairs
    apply sumRange_congr; intro v hv
    exact sumRange_lt_eq (Nat.le_of_lt hv) (fun u => g u v)
  have e2 : sumRange N (fun u => sumRange N (fun v => if v < u then g v u else 0)) = sumPairs N g := by
    unfold sumPairs
    apply sumRange_congr; intro u hu
    exact sumRange_lt_eq (Nat.le_of_lt hu) (fun v => g v u)
  rw [e1, e2]; omega

/-! ### Order-Free 2-Pair and 3-Triple 4-AP Predicates -/

def sort2 (a b : Nat) : Nat × Nat :=
  if a < b then (a, b) else (b, a)

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if c ≤ x then (c, x, y)
  else if c ≤ y then (x, c, y)
  else (x, y, c)

theorem sort3_strict {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let (x, y, z) := sort3 a b c
    x < y ∧ y < z ∧ ∀ w, memNat w [x, y, z] = memNat w [a, b, c] := by
  by_cases h1 : a ≤ b
  · by_cases h2 : c ≤ a
    · simp only [sort3, h1, h2, ite_true]
      refine ⟨by omega, by omega, fun w => ?_⟩
      simp only [memNat, Bool.or_false]; cases w == c <;> cases w == a <;> cases w == b <;> rfl
    · by_cases h3 : c ≤ b
      · simp only [sort3, h1, h2, h3, ite_true, ite_false]
        refine ⟨by omega, by omega, fun w => ?_⟩
        simp only [memNat, Bool.or_false]; cases w == a <;> cases w == c <;> cases w == b <;> rfl
      · simp only [sort3, h1, h2, h3, ite_true, ite_false]
        exact ⟨by omega, by omega, fun _ => trivial⟩
  · by_cases h2 : c ≤ b
    · simp only [sort3, h1, h2, ite_true, ite_false]
      refine ⟨by omega, by omega, fun w => ?_⟩
      simp only [memNat, Bool.or_false]; cases w == c <;> cases w == a <;> cases w == b <;> rfl
    · by_cases h3 : c ≤ a
      · simp only [sort3, h1, h2, h3, ite_true, ite_false]
        refine ⟨by omega, by omega, fun w => ?_⟩
        simp only [memNat, Bool.or_false]; cases w == a <;> cases w == c <;> cases w == b <;> rfl
      · simp only [sort3, h1, h2, h3, ite_false]
        refine ⟨by omega, by omega, fun w => ?_⟩
        simp only [memNat, Bool.or_false]; cases w == a <;> cases w == c <;> cases w == b <;> rfl

theorem sort3_of_sorted {a b c : Nat} (hab : a < b) (hbc : b < c) :
    sort3 a b c = (a, b, c) := by
  unfold sort3
  rw [ite_eq_left (by omega : a ≤ b)]; dsimp only
  rw [ite_eq_right (by omega : ¬ (c ≤ a)), ite_eq_right (by omega : ¬ (c ≤ b))]

theorem sort3_eq_of_mem {a b c a' b' c' : Nat}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (h1' : a' ≠ b') (h2' : a' ≠ c') (h3' : b' ≠ c')
    (hm : ∀ w, memNat w [a, b, c] = memNat w [a', b', c']) :
    sort3 a b c = sort3 a' b' c' := by
  have s1 := sort3_strict h1 h2 h3
  have s2 := sort3_strict h1' h2' h3'
  match hs1 : sort3 a b c, hs2 : sort3 a' b' c' with
  | (x1, y1, z1), (x2, y2, z2) =>
    rw [hs1] at s1; rw [hs2] at s2
    have hlist := strictlySorted_ext
      (show StrictlySorted [x1, y1, z1] from ⟨s1.1, s1.2.1, trivial⟩)
      (show StrictlySorted [x2, y2, z2] from ⟨s2.1, s2.2.1, trivial⟩)
      (fun w => by rw [s1.2.2 w, s2.2.2 w, hm w])
    cases hlist; rfl

def is4AP22U (a b c d : Nat) : Bool :=
  a != b && c != d &&
  let (a1, a2) := sort2 a b
  let (c1, c2) := sort2 c d
  is4APDisjPairs a1 a2 c1 c2

def is4AP3U (a b c w : Nat) : Bool :=
  a != b && a != c && b != c &&
  let (x, y, z) := sort3 a b c
  is4APTripleWith x y z w

theorem sumPairs_is4AP22U_le_6 (N a b : Nat) :
    sumPairs N (fun p q => bInt (is4AP22U a b p q = true)) ≤ 6 := by
  by_cases hab : a = b
  · subst hab
    have hz : sumPairs N (fun p q => bInt (is4AP22U a a p q = true)) = 0 :=
      sumPairs_eq_zero (fun p q _ _ => by simp [is4AP22U, bInt])
    omega
  · have hlt : (sort2 a b).1 < (sort2 a b).2 := by unfold sort2; split <;> omega
    have hcon : ∀ p q, p < q → q < N →
        bInt (is4AP22U a b p q = true) = bInt (is4APDisjPairs (sort2 a b).1 (sort2 a b).2 p q = true) := by
      intro p q hpq _
      unfold is4AP22U
      have h1 : (a != b) = true := bne_iff_ne.mpr hab
      have h2 : (p != q) = true := bne_iff_ne.mpr (by omega)
      have hs : sort2 p q = (p, q) := by unfold sort2; rw [ite_eq_left hpq]
      rw [h1, h2, hs]; rfl
    rw [sumPairs_congr hcon]
    exact sumPairs_is4APDisjPairs_le_6 hlt

theorem sumRange_is4AP3U_le_2 (N a b c : Nat) :
    sumRange N (fun w => bInt (is4AP3U a b c w = true)) ≤ 2 := by
  by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨h1, h2, h3⟩ := hd
    have hs := sort3_strict h1 h2 h3
    match hst : sort3 a b c with
    | (x, y, z) =>
      rw [hst] at hs
      have hcon : ∀ w, w < N → bInt (is4AP3U a b c w = true) = bInt (is4APTripleWith x y z w = true) := by
        intro w _
        unfold is4AP3U
        rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, bne_iff_ne.mpr h3, hst]; rfl
      rw [sumRange_congr hcon]
      exact sumRange_is4APTripleWith_le_2 hs.1 hs.2.1
  · have hz : sumRange N (fun w => bInt (is4AP3U a b c w = true)) = 0 := by
      apply sumRange_eq_zero; intro w _
      have hf : is4AP3U a b c w = false := by
        unfold is4AP3U
        by_cases e1 : a = b
        · subst e1; simp
        · by_cases e2 : a = c
          · subst e2; simp
          · have e3 : b = c := by omega
            subst e3; simp
      rw [hf]; rfl
    omega

theorem is4APTripleWith_eq_has4AP_union {x y z w : Nat}
    (hxy : x < y) (hyz : y < z) (hx : w ≠ x) (hy : w ≠ y) (hz : w ≠ z) :
    is4APTripleWith x y z w = has4APList (unionSorted [w] [x, y, z]) := by
  unfold is4APTripleWith unionSorted insSorted
  by_cases c1 : w < x
  · simp only [c1, ite_true, unionSorted]; exact (has4APList_len4 c1 hxy hyz).symm
  · have hnx : (w == x) = false := beq_false_of_ne hx
    simp only [c1, hnx, ite_false, Bool.false_eq_true, insSorted]
    by_cases c2 : w < y
    · simp only [c2, ite_true, unionSorted]; exact (has4APList_len4 (by omega) c2 hyz).symm
    · have hny : (w == y) = false := beq_false_of_ne hy
      simp only [c2, hny, ite_false, Bool.false_eq_true]
      by_cases c3 : w < z
      · simp only [c3, ite_true, unionSorted]; exact (has4APList_len4 hxy (by omega) c3).symm
      · have hnz : (w == z) = false := beq_false_of_ne hz
        simp only [c3, hnz, ite_false, Bool.false_eq_true, unionSorted]
        exact (has4APList_len4 hxy hyz (by omega)).symm

theorem is4AP3U_of_4ap {a b c w t d : Nat} (hd : 0 < d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (haw : w ≠ a) (hbw : w ≠ b) (hcw : w ≠ c)
    (hm : ∀ z, memNat z [a, b, c, w] = memNat z [t, t + d, t + 2 * d, t + 3 * d]) :
    is4AP3U a b c w = true := by
  have hs := sort3_strict hab hac hbc
  match hst : sort3 a b c with
  | (x, y, z) =>
    rw [hst] at hs
    have hwx : w ≠ x := fun e => by
      have m1 : memNat w [x, y, z] = true := by rw [e]; simp [memNat]
      rw [hs.2.2 w] at m1; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m1; omega
    have hwy : w ≠ y := fun e => by
      have m1 : memNat w [x, y, z] = true := by rw [e]; simp [memNat]
      rw [hs.2.2 w] at m1; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m1; omega
    have hwz : w ≠ z := fun e => by
      have m1 : memNat w [x, y, z] = true := by rw [e]; simp [memNat]
      rw [hs.2.2 w] at m1; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m1; omega
    unfold is4AP3U
    rw [bne_iff_ne.mpr hab, bne_iff_ne.mpr hac, bne_iff_ne.mpr hbc, hst]
    dsimp only; rw [Bool.true_and, Bool.true_and, Bool.true_and]
    rw [is4APTripleWith_eq_has4AP_union hs.1 hs.2.1 hwx hwy hwz]
    have heq : unionSorted [w] [x, y, z] = [t, t + d, t + 2 * d, t + 3 * d] := by
      apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hs.1, hs.2.1, trivial⟩))
        (show StrictlySorted [t, t + d, t + 2 * d, t + 3 * d] from ⟨by omega, by omega, by omega, trivial⟩)
      intro u; rw [memNat_unionSorted, hs.2.2 u, ← hm u]
      simp only [memNat, Bool.or_false]; cases u == w <;> cases u == a <;> cases u == b <;> cases u == c <;> rfl
    rw [heq]
    exact (is4APList_len4_iff (show StrictlySorted [t, t + d, t + 2 * d, t + 3 * d] from ⟨by omega, by omega, by omega, trivial⟩) rfl).mpr ⟨t, d, hd, rfl⟩

theorem is4AP22U_of_4ap {a b c d t s : Nat} (hs_pos : 0 < s)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hm : ∀ z, memNat z [a, b, c, d] = memNat z [t, t + s, t + 2 * s, t + 3 * s]) :
    is4AP22U a b c d = true := by
  have ha_lt : (sort2 a b).1 < (sort2 a b).2 := by unfold sort2; split <;> omega
  have hc_lt : (sort2 c d).1 < (sort2 c d).2 := by unfold sort2; split <;> omega
  have hma : ∀ z, memNat z [(sort2 a b).1, (sort2 a b).2] = memNat z [a, b] := by
    intro z; unfold sort2; split <;> (simp only [memNat, Bool.or_false]; try (cases z == a <;> cases z == b <;> rfl))
  have hmc : ∀ z, memNat z [(sort2 c d).1, (sort2 c d).2] = memNat z [c, d] := by
    intro z; unfold sort2; split <;> (simp only [memNat, Bool.or_false]; try (cases z == c <;> cases z == d <;> rfl))
  have heq : unionRow3 (.two (sort2 a b).1 (sort2 a b).2) (.two (sort2 c d).1 (sort2 c d).2) =
      [t, t + s, t + 2 * s, t + 3 * s] := by
    apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [(sort2 c d).1, (sort2 c d).2] from ⟨hc_lt, trivial⟩))
      (show StrictlySorted [t, t + s, t + 2 * s, t + 3 * s] from ⟨by omega, by omega, by omega, trivial⟩)
    intro z; rw [memNat_unionSorted]
    change (memNat z [(sort2 a b).1, (sort2 a b).2] || memNat z [(sort2 c d).1, (sort2 c d).2]) = _
    rw [hma z, hmc z, ← hm z]
    simp only [memNat, Bool.or_false, Bool.or_assoc]
  unfold is4AP22U is4APDisjPairs
  rw [bne_iff_ne.mpr hab, bne_iff_ne.mpr hcd]
  dsimp only; rw [heq]
  have h4 := (is4APList_len4_iff (show StrictlySorted [t, t + s, t + 2 * s, t + 3 * s] from ⟨by omega, by omega, by omega, trivial⟩) rfl).mpr ⟨t, s, hs_pos, rfl⟩
  simp [h4]

theorem is4APTripleWith_ne {x y z i : Nat} (hxy : x < y) (hyz : y < z) (h : is4APTripleWith x y z i = true) :
    i ≠ x ∧ i ≠ y ∧ i ≠ z := by
  unfold is4APTripleWith at h
  refine ⟨?_, ?_, ?_⟩
  · intro e; subst e; simp [Nat.lt_irrefl] at h
  · intro e; subst e
    have h1 : ¬ (i < x) := by omega
    have h2 : (i == x) = false := beq_false_of_ne (by omega)
    simp [h1, h2, Nat.lt_irrefl] at h
  · intro e; subst e
    have h1 : ¬ (i < x) := by omega
    have h2 : (i == x) = false := beq_false_of_ne (by omega)
    have h3 : ¬ (i < y) := by omega
    have h4 : (i == y) = false := beq_false_of_ne (by omega)
    simp [h1, h2, h3, h4, Nat.lt_irrefl] at h

/-! ### Exact `c6Count - commonComp = mixedCompSum` Cancellation via Insertion Swaps -/

def commonComp3 (N p1 p2 p3 q1 q2 q3 : Nat) : Int :=
  let (a1, a2, a3) := sort3 p1 p2 p3
  let (b1, b2, b3) := sort3 q1 q2 q3
  commonComp N a1 a2 a3 b1 b2 b3

theorem commonComp3_symm (N p1 p2 p3 q1 q2 q3 : Nat) :
    commonComp3 N p1 p2 p3 q1 q2 q3 = commonComp3 N q1 q2 q3 p1 p2 p3 := by
  dsimp only [commonComp3, commonComp]
  match sort3 p1 p2 p3, sort3 q1 q2 q3 with
  | (a1, a2, a3), (b1, b2, b3) =>
    apply sumRange_congr; intro i _
    by_cases h1 : is4APTripleWith a1 a2 a3 i = true <;>
    by_cases h2 : is4APTripleWith b1 b2 b3 i = true <;>
    simp [bInt, h1, h2]

theorem commonComp3_perm_left {N p1 p2 p3 p1' p2' p3' q1 q2 q3 : Nat}
    (h1 : p1 ≠ p2) (h2 : p1 ≠ p3) (h3 : p2 ≠ p3)
    (h1' : p1' ≠ p2') (h2' : p1' ≠ p3') (h3' : p2' ≠ p3')
    (hm : ∀ w, memNat w [p1, p2, p3] = memNat w [p1', p2', p3']) :
    commonComp3 N p1 p2 p3 q1 q2 q3 = commonComp3 N p1' p2' p3' q1 q2 q3 := by
  unfold commonComp3; rw [sort3_eq_of_mem h1 h2 h3 h1' h2' h3' hm]

theorem commonComp3_perm_right {N p1 p2 p3 q1 q2 q3 q1' q2' q3' : Nat}
    (h1 : q1 ≠ q2) (h2 : q1 ≠ q3) (h3 : q2 ≠ q3)
    (h1' : q1' ≠ q2') (h2' : q1' ≠ q3') (h3' : q2' ≠ q3')
    (hm : ∀ w, memNat w [q1, q2, q3] = memNat w [q1', q2', q3']) :
    commonComp3 N p1 p2 p3 q1 q2 q3 = commonComp3 N p1 p2 p3 q1' q2' q3' := by
  unfold commonComp3; rw [sort3_eq_of_mem h1 h2 h3 h1' h2' h3' hm]

def c6Sym (N u0 u1 u2 u3 u4 u5 : Nat) : Int :=
  commonComp3 N u0 u1 u2 u3 u4 u5
  + commonComp3 N u0 u1 u3 u2 u4 u5
  + commonComp3 N u0 u1 u4 u2 u3 u5
  + commonComp3 N u0 u1 u5 u2 u3 u4
  + commonComp3 N u0 u2 u3 u1 u4 u5
  + commonComp3 N u0 u2 u4 u1 u3 u5
  + commonComp3 N u0 u2 u5 u1 u3 u4
  + commonComp3 N u0 u3 u4 u1 u2 u5
  + commonComp3 N u0 u3 u5 u1 u2 u4
  + commonComp3 N u0 u4 u5 u1 u2 u3

def mixedCompSum (N a b c x y z : Nat) : Int :=
  commonComp3 N a b x c y z + commonComp3 N a b y c x z + commonComp3 N a b z c x y
  + commonComp3 N a c x b y z + commonComp3 N a c y b x z + commonComp3 N a c z b x y
  + commonComp3 N b c x a y z + commonComp3 N b c y a x z + commonComp3 N b c z a x y

private def pairwiseNe6 (u0 u1 u2 u3 u4 u5 : Nat) : Prop :=
  u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u0 ≠ u4 ∧ u0 ≠ u5 ∧
  u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u1 ≠ u5 ∧
  u2 ≠ u3 ∧ u2 ≠ u4 ∧ u2 ≠ u5 ∧
  u3 ≠ u4 ∧ u3 ≠ u5 ∧ u4 ≠ u5

private theorem cc3_swap12 {N a b c d e f : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    commonComp3 N a b c d e f = commonComp3 N b a c d e f :=
  commonComp3_perm_left hab hac hbc hab.symm hbc hac
    (fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> rfl)

private theorem cc3_swap23 {N a b c d e f : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    commonComp3 N a b c d e f = commonComp3 N a c b d e f :=
  commonComp3_perm_left hab hac hbc hac hab hbc.symm
    (fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> rfl)

private theorem cc3_rswap12 {N a b c d e f : Nat} (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    commonComp3 N a b c d e f = commonComp3 N a b c e d f :=
  commonComp3_perm_right hde hdf hef hde.symm hef hdf
    (fun w => by simp only [memNat, Bool.or_false]; cases w == d <;> cases w == e <;> cases w == f <;> rfl)

private theorem cc3_rswap23 {N a b c d e f : Nat} (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    commonComp3 N a b c d e f = commonComp3 N a b c d f e :=
  commonComp3_perm_right hde hdf hef hdf hde hef.symm
    (fun w => by simp only [memNat, Bool.or_false]; cases w == d <;> cases w == e <;> cases w == f <;> rfl)

private theorem c6Sym_swap01 {N u0 u1 u2 u3 u4 u5 : Nat} (hd : pairwiseNe6 u0 u1 u2 u3 u4 u5) :
    c6Sym N u0 u1 u2 u3 u4 u5 = c6Sym N u1 u0 u2 u3 u4 u5 := by
  obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hd
  unfold c6Sym
  have e0 := cc3_swap12 (N := N) (d := u3) (e := u4) (f := u5) n01 n02 n12
  have e1 := cc3_swap12 (N := N) (d := u2) (e := u4) (f := u5) n01 n03 n13
  have e2 := cc3_swap12 (N := N) (d := u2) (e := u3) (f := u5) n01 n04 n14
  have e3 := cc3_swap12 (N := N) (d := u2) (e := u3) (f := u4) n01 n05 n15
  have e4 : commonComp3 N u0 u2 u3 u1 u4 u5 = commonComp3 N u1 u4 u5 u0 u2 u3 := commonComp3_symm ..
  have e5 : commonComp3 N u0 u2 u4 u1 u3 u5 = commonComp3 N u1 u3 u5 u0 u2 u4 := commonComp3_symm ..
  have e6 : commonComp3 N u0 u2 u5 u1 u3 u4 = commonComp3 N u1 u3 u4 u0 u2 u5 := commonComp3_symm ..
  have e7 : commonComp3 N u0 u3 u4 u1 u2 u5 = commonComp3 N u1 u2 u5 u0 u3 u4 := commonComp3_symm ..
  have e8 : commonComp3 N u0 u3 u5 u1 u2 u4 = commonComp3 N u1 u2 u4 u0 u3 u5 := commonComp3_symm ..
  have e9 : commonComp3 N u0 u4 u5 u1 u2 u3 = commonComp3 N u1 u2 u3 u0 u4 u5 := commonComp3_symm ..
  omega

private theorem c6Sym_swap12 {N u0 u1 u2 u3 u4 u5 : Nat} (hd : pairwiseNe6 u0 u1 u2 u3 u4 u5) :
    c6Sym N u0 u1 u2 u3 u4 u5 = c6Sym N u0 u2 u1 u3 u4 u5 := by
  obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hd
  unfold c6Sym
  have e0 := cc3_swap23 (N := N) (d := u3) (e := u4) (f := u5) n01 n02 n12
  have e7 := cc3_rswap12 (N := N) (a := u0) (b := u3) (c := u4) n12 n15 n25
  have e8 := cc3_rswap12 (N := N) (a := u0) (b := u3) (c := u5) n12 n14 n24
  have e9 := cc3_rswap12 (N := N) (a := u0) (b := u4) (c := u5) n12 n13 n23
  omega

private theorem c6Sym_swap23 {N u0 u1 u2 u3 u4 u5 : Nat} (hd : pairwiseNe6 u0 u1 u2 u3 u4 u5) :
    c6Sym N u0 u1 u2 u3 u4 u5 = c6Sym N u0 u1 u3 u2 u4 u5 := by
  obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hd
  unfold c6Sym
  have e2 := cc3_rswap12 (N := N) (a := u0) (b := u1) (c := u4) n23 n25 n35
  have e3 := cc3_rswap12 (N := N) (a := u0) (b := u1) (c := u5) n23 n24 n34
  have e4 := cc3_swap23 (N := N) (d := u1) (e := u4) (f := u5) n02 n03 n23
  have e9 := cc3_rswap23 (N := N) (a := u0) (b := u4) (c := u5) n12 n13 n23
  omega

private theorem c6Sym_swap34 {N u0 u1 u2 u3 u4 u5 : Nat} (hd : pairwiseNe6 u0 u1 u2 u3 u4 u5) :
    c6Sym N u0 u1 u2 u3 u4 u5 = c6Sym N u0 u1 u2 u4 u3 u5 := by
  obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hd
  unfold c6Sym
  have e0 := cc3_rswap12 (N := N) (a := u0) (b := u1) (c := u2) n34 n35 n45
  have e3 := cc3_rswap23 (N := N) (a := u0) (b := u1) (c := u5) n23 n24 n34
  have e6 := cc3_rswap23 (N := N) (a := u0) (b := u2) (c := u5) n13 n14 n34
  have e7 := cc3_swap23 (N := N) (d := u1) (e := u2) (f := u5) n03 n04 n34
  omega

private theorem c6Sym_swap45 {N u0 u1 u2 u3 u4 u5 : Nat} (hd : pairwiseNe6 u0 u1 u2 u3 u4 u5) :
    c6Sym N u0 u1 u2 u3 u4 u5 = c6Sym N u0 u1 u2 u3 u5 u4 := by
  obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hd
  unfold c6Sym
  have e0 := cc3_rswap23 (N := N) (a := u0) (b := u1) (c := u2) n34 n35 n45
  have e1 := cc3_rswap23 (N := N) (a := u0) (b := u1) (c := u3) n24 n25 n45
  have e4 := cc3_rswap23 (N := N) (a := u0) (b := u2) (c := u3) n14 n15 n45
  have e9 := cc3_swap23 (N := N) (d := u1) (e := u2) (f := u3) n04 n05 n45
  omega

theorem c6Count_sub_commonComp_eq_mixed {N a b c x y z : Nat}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hlen6 : (unionRow3 (.three a b c) (.three x y z)).length = 6) :
    c6Count N (unionRow3 (.three a b c) (.three x y z)) - commonComp N a b c x y z =
    mixedCompSum N a b c x y z := by
  have hdisj := disjoint_of_length_unionSorted
    (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
    (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩) hlen6
  have hne : ∀ u, memNat u [a, b, c] = true → ∀ v, memNat v [x, y, z] = true → u ≠ v := by
    intro u hu v hv heq; subst heq; have := hdisj u hu; rw [this] at hv; cases hv
  have nax : a ≠ x := hne a (by simp [memNat]) x (by simp [memNat])
  have nay : a ≠ y := hne a (by simp [memNat]) y (by simp [memNat])
  have naz : a ≠ z := hne a (by simp [memNat]) z (by simp [memNat])
  have nbx : b ≠ x := hne b (by simp [memNat]) x (by simp [memNat])
  have nby : b ≠ y := hne b (by simp [memNat]) y (by simp [memNat])
  have nbz : b ≠ z := hne b (by simp [memNat]) z (by simp [memNat])
  have ncx : c ≠ x := hne c (by simp [memNat]) x (by simp [memNat])
  have ncy : c ≠ y := hne c (by simp [memNat]) y (by simp [memNat])
  have ncz : c ≠ z := hne c (by simp [memNat]) z (by simp [memNat])
  have hpd0 : pairwiseNe6 a b c x y z :=
    ⟨by omega, by omega, nax, nay, naz, by omega, nbx, nby, nbz, ncx, ncy, ncz, by omega, by omega, by omega⟩
  -- Step 1: c6Sym N a b c x y z = commonComp N a b c x y z + mixedCompSum N a b c x y z!
  have hbase : c6Sym N a b c x y z = commonComp N a b c x y z + mixedCompSum N a b c x y z := by
    unfold c6Sym mixedCompSum
    have hc0 : commonComp3 N a b c x y z = commonComp N a b c x y z := by
      unfold commonComp3; rw [sort3_of_sorted hab hbc, sort3_of_sorted hxy hyz]
    have h9 : commonComp3 N a y z b c x = commonComp3 N b c x a y z := commonComp3_symm ..
    have h8 : commonComp3 N a x z b c y = commonComp3 N b c y a x z := commonComp3_symm ..
    have h7 : commonComp3 N a x y b c z = commonComp3 N b c z a x y := commonComp3_symm ..
    omega
  -- Step 2: Sort (a, b, c, x, y, z) into (r0, r1, r2, r3, r4, r5) via 3 insertion passes!
  -- Pass 1: push c into sorted [x, y, z] -> [p0, p1, p2, p3]
  have hp1 : ∃ p0 p1 p2 p3 : Nat, p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧
      pairwiseNe6 a b p0 p1 p2 p3 ∧
      (∀ w, memNat w [a, b, p0, p1, p2, p3] = memNat w [a, b, c, x, y, z]) ∧
      c6Sym N a b c x y z = c6Sym N a b p0 p1 p2 p3 := by
    by_cases h1 : c < x
    · exact ⟨c, x, y, z, h1, hxy, hyz, hpd0, fun _ => rfl, rfl⟩
    · have hxc : x < c := by omega
      have e1 := c6Sym_swap23 (N := N) hpd0
      have pd1 : pairwiseNe6 a b x c y z :=
        ⟨by omega, nax, by omega, nay, naz, nbx, by omega, nby, nbz, ncx.symm, by omega, by omega, ncy, ncz, by omega⟩
      by_cases h2 : c < y
      · exact ⟨x, c, y, z, hxc, h2, hyz, pd1,
          fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> cases w == x <;> cases w == y <;> cases w == z <;> rfl, e1⟩
      · have hyc : y < c := by omega
        have e2 := c6Sym_swap34 (N := N) pd1
        have pd2 : pairwiseNe6 a b x y c z :=
          ⟨by omega, nax, nay, by omega, naz, nbx, nby, by omega, nbz, by omega, ncx.symm, by omega, ncy.symm, by omega, ncz⟩
        by_cases h3 : c < z
        · exact ⟨x, y, c, z, hxy, hyc, h3, pd2,
            fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> cases w == x <;> cases w == y <;> cases w == z <;> rfl, e1.trans e2⟩
        · have hzc : z < c := by omega
          have e3 := c6Sym_swap45 (N := N) pd2
          have pd3 : pairwiseNe6 a b x y z c :=
            ⟨by omega, nax, nay, naz, by omega, nbx, nby, nbz, by omega, by omega, by omega, ncx.symm, by omega, ncy.symm, ncz.symm⟩
          exact ⟨x, y, z, c, hxy, hyz, hzc, pd3,
            fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == c <;> cases w == x <;> cases w == y <;> cases w == z <;> rfl, e1.trans (e2.trans e3)⟩
  obtain ⟨p0, p1, p2, p3, hp01, hp12, hp23, hpd1, hm1, heq1⟩ := hp1
  -- Pass 2: push b into sorted [p0, p1, p2, p3] -> [q0, q1, q2, q3, q4]
  have hp2 : ∃ q0 q1 q2 q3 q4 : Nat, q0 < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4 ∧
      pairwiseNe6 a q0 q1 q2 q3 q4 ∧
      (∀ w, memNat w [a, q0, q1, q2, q3, q4] = memNat w [a, b, p0, p1, p2, p3]) ∧
      c6Sym N a b p0 p1 p2 p3 = c6Sym N a q0 q1 q2 q3 q4 := by
    obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hpd1
    by_cases h1 : b < p0
    · exact ⟨b, p0, p1, p2, p3, h1, hp01, hp12, hp23,
        ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩, fun _ => rfl, rfl⟩
    · have e1 := c6Sym_swap12 (N := N) ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩
      have pd1 : pairwiseNe6 a p0 b p1 p2 p3 :=
        ⟨n02,n01,n03,n04,n05,n12.symm,n23,n24,n25,n13,n14,n15,n34,n35,n45⟩
      by_cases h2 : b < p1
      · exact ⟨p0, b, p1, p2, p3, by omega, h2, hp12, hp23, pd1,
          fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == p0 <;> cases w == p1 <;> cases w == p2 <;> cases w == p3 <;> rfl, e1⟩
      · have e2 := c6Sym_swap23 (N := N) pd1
        have pd2 : pairwiseNe6 a p0 p1 b p2 p3 :=
          ⟨n02,n03,n01,n04,n05,n23,n12.symm,n24,n25,n13.symm,n34,n35,n14,n15,n45⟩
        by_cases h3 : b < p2
        · exact ⟨p0, p1, b, p2, p3, hp01, by omega, h3, hp23, pd2,
            fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == p0 <;> cases w == p1 <;> cases w == p2 <;> cases w == p3 <;> rfl, e1.trans e2⟩
        · have e3 := c6Sym_swap34 (N := N) pd2
          have pd3 : pairwiseNe6 a p0 p1 p2 b p3 :=
            ⟨n02,n03,n04,n01,n05,n23,n24,n12.symm,n25,n34,n13.symm,n35,n14.symm,n45,n15⟩
          by_cases h4 : b < p3
          · exact ⟨p0, p1, p2, b, p3, hp01, hp12, by omega, h4, pd3,
              fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == p0 <;> cases w == p1 <;> cases w == p2 <;> cases w == p3 <;> rfl, e1.trans (e2.trans e3)⟩
          · have e4 := c6Sym_swap45 (N := N) pd3
            have pd4 : pairwiseNe6 a p0 p1 p2 p3 b :=
              ⟨n02,n03,n04,n05,n01,n23,n24,n25,n12.symm,n34,n35,n13.symm,n45,n14.symm,n15.symm⟩
            exact ⟨p0, p1, p2, p3, b, hp01, hp12, hp23, by omega, pd4,
              fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == p0 <;> cases w == p1 <;> cases w == p2 <;> cases w == p3 <;> rfl, e1.trans (e2.trans (e3.trans e4))⟩
  obtain ⟨q0, q1, q2, q3, q4, hq01, hq12, hq23, hq34, hpd2, hm2, heq2⟩ := hp2
  -- Pass 3: push a into sorted [q0, q1, q2, q3, q4] -> [r0, r1, r2, r3, r4, r5]
  have hp3 : ∃ r0 r1 r2 r3 r4 r5 : Nat, r0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < r4 ∧ r4 < r5 ∧
      (∀ w, memNat w [r0, r1, r2, r3, r4, r5] = memNat w [a, q0, q1, q2, q3, q4]) ∧
      c6Sym N a q0 q1 q2 q3 q4 = c6Sym N r0 r1 r2 r3 r4 r5 := by
    obtain ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩ := hpd2
    by_cases h1 : a < q0
    · exact ⟨a, q0, q1, q2, q3, q4, h1, hq01, hq12, hq23, hq34, fun _ => rfl, rfl⟩
    · have e1 := c6Sym_swap01 (N := N) ⟨n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45⟩
      have pd1 : pairwiseNe6 q0 a q1 q2 q3 q4 :=
        ⟨n01.symm,n12,n13,n14,n15,n02,n03,n04,n05,n23,n24,n25,n34,n35,n45⟩
      by_cases h2 : a < q1
      · exact ⟨q0, a, q1, q2, q3, q4, by omega, h2, hq12, hq23, hq34,
          fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == q0 <;> cases w == q1 <;> cases w == q2 <;> cases w == q3 <;> cases w == q4 <;> rfl, e1⟩
      · have e2 := c6Sym_swap12 (N := N) pd1
        have pd2 : pairwiseNe6 q0 q1 a q2 q3 q4 :=
          ⟨n12,n01.symm,n13,n14,n15,n02.symm,n23,n24,n25,n03,n04,n05,n34,n35,n45⟩
        by_cases h3 : a < q2
        · exact ⟨q0, q1, a, q2, q3, q4, hq01, by omega, h3, hq23, hq34,
            fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == q0 <;> cases w == q1 <;> cases w == q2 <;> cases w == q3 <;> cases w == q4 <;> rfl, e1.trans e2⟩
        · have e3 := c6Sym_swap23 (N := N) pd2
          have pd3 : pairwiseNe6 q0 q1 q2 a q3 q4 :=
            ⟨n12,n13,n01.symm,n14,n15,n23,n02.symm,n24,n25,n03.symm,n34,n35,n04,n05,n45⟩
          by_cases h4 : a < q3
          · exact ⟨q0, q1, q2, a, q3, q4, hq01, hq12, by omega, h4, hq34,
              fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == q0 <;> cases w == q1 <;> cases w == q2 <;> cases w == q3 <;> cases w == q4 <;> rfl, e1.trans (e2.trans e3)⟩
          · have e4 := c6Sym_swap34 (N := N) pd3
            have pd4 : pairwiseNe6 q0 q1 q2 q3 a q4 :=
              ⟨n12,n13,n14,n01.symm,n15,n23,n24,n02.symm,n25,n34,n03.symm,n35,n04.symm,n45,n05⟩
            by_cases h5 : a < q4
            · exact ⟨q0, q1, q2, q3, a, q4, hq01, hq12, hq23, by omega, h5,
                fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == q0 <;> cases w == q1 <;> cases w == q2 <;> cases w == q3 <;> cases w == q4 <;> rfl, e1.trans (e2.trans (e3.trans e4))⟩
            · have e5 := c6Sym_swap45 (N := N) pd4
              exact ⟨q0, q1, q2, q3, q4, a, hq01, hq12, hq23, hq34, by omega,
                fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == q0 <;> cases w == q1 <;> cases w == q2 <;> cases w == q3 <;> cases w == q4 <;> rfl, e1.trans (e2.trans (e3.trans (e4.trans e5)))⟩
  obtain ⟨r0, r1, r2, r3, r4, r5, hr01, hr12, hr23, hr34, hr45, hm3, heq3⟩ := hp3
  have hU_eq : unionRow3 (.three a b c) (.three x y z) = [r0, r1, r2, r3, r4, r5] := by
    apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩))
      (show StrictlySorted [r0, r1, r2, r3, r4, r5] from ⟨hr01, hr12, hr23, hr34, hr45, trivial⟩)
    intro w; rw [hm3 w, hm2 w, hm1 w]; rw [memNat_unionSorted]
    change (memNat w [a, b, c] || memNat w [x, y, z]) = _
    simp only [memNat, Bool.or_false, Bool.or_assoc]
  have hc6_eq : c6Count N [r0, r1, r2, r3, r4, r5] = c6Sym N r0 r1 r2 r3 r4 r5 := by
    unfold c6Count c6Sym commonComp3
    rw [sort3_of_sorted hr01 hr12, sort3_of_sorted hr34 hr45,
        sort3_of_sorted hr01 (by omega), sort3_of_sorted (by omega) hr45,
        sort3_of_sorted hr01 (by omega), sort3_of_sorted hr23 (by omega),
        sort3_of_sorted hr01 (by omega), sort3_of_sorted hr23 hr34,
        sort3_of_sorted (by omega) hr23, sort3_of_sorted (by omega) hr45,
        sort3_of_sorted (by omega) (by omega), sort3_of_sorted (by omega) (by omega),
        sort3_of_sorted (by omega) (by omega), sort3_of_sorted (by omega) hr34,
        sort3_of_sorted (by omega) hr34, sort3_of_sorted hr12 (by omega),
        sort3_of_sorted (by omega) (by omega), sort3_of_sorted hr12 (by omega),
        sort3_of_sorted (by omega) hr45, sort3_of_sorted hr12 hr23]
  rw [hU_eq, hc6_eq, ← heq3, ← heq2, ← heq1, hbase]; omega

/-! ## Section 2: Pointwise `deltaW` Bounds for Sizes ≤ 5 -/

private theorem wTake_prod4_of_countBoth (inI inJ : Nat → Bool) (u0 u1 u2 u3 : Nat) :
    (countBoth inI inJ [u0, u1, u2, u3] = 0 →
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 = 1) ∧
    (countBoth inI inJ [u0, u1, u2, u3] = 1 →
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 = 15) ∧
    (countBoth inI inJ [u0, u1, u2, u3] = 2 →
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 = 225) := by
  simp only [countBoth, wTake]
  cases inI u0 && inJ u0 <;> cases inI u1 && inJ u1 <;>
  cases inI u2 && inJ u2 <;> cases inI u3 && inJ u3 <;> simp

private theorem five_disj_bound (c0 c1 c2 c3 c4 : Bool)
    (hexcl : (c1 = true → c0 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false) ∧
             (c2 = true → c0 = false ∧ c1 = false ∧ c3 = false ∧ c4 = false) ∧
             (c3 = true → c0 = false ∧ c1 = false ∧ c2 = false ∧ c4 = false)) :
    absInt ((if (c0 || c1 || c2 || c3 || c4) = true then (-8 : Int) else 0) -
      ((if c0 = true then -8 else 0) + (if c1 = true then -8 else 0) + (if c2 = true then -8 else 0) +
       (if c3 = true then -8 else 0) + (if c4 = true then -8 else 0))) ≤
    8 * (if (c4 && c0) = true then 1 else 0) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp_all [absInt]

private theorem five_ov1_bound (c0 c1 c2 c3 c4 : Bool)
    (hexcl : (c1 = true → c0 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false) ∧
             (c2 = true → c0 = false ∧ c1 = false ∧ c3 = false ∧ c4 = false) ∧
             (c3 = true → c0 = false ∧ c1 = false ∧ c2 = false ∧ c4 = false)) :
    (absInt (15 * (if (c0 || c1 || c2 || c3 || c4) = true then (-8 : Int) else 0) +
        (if c0 = true then -8 else 0) -
        15 * ((if c1 = true then -8 else 0) + (if c2 = true then -8 else 0) +
              (if c3 = true then -8 else 0) + (if c4 = true then -8 else 0))) ≤
      128 * ((if c0 = true then 1 else 0) + (if (c4 && c0) = true then 1 else 0))) ∧
    (absInt (15 * (if (c0 || c1 || c2 || c3 || c4) = true then (-8 : Int) else 0) +
        (if c1 = true then -8 else 0) -
        15 * ((if c0 = true then -8 else 0) + (if c2 = true then -8 else 0) +
              (if c3 = true then -8 else 0) + (if c4 = true then -8 else 0))) ≤
      128 * ((if c1 = true then 1 else 0) + (if (c4 && c0) = true then 1 else 0))) ∧
    (absInt (15 * (if (c0 || c1 || c2 || c3 || c4) = true then (-8 : Int) else 0) +
        (if c2 = true then -8 else 0) -
        15 * ((if c0 = true then -8 else 0) + (if c1 = true then -8 else 0) +
              (if c3 = true then -8 else 0) + (if c4 = true then -8 else 0))) ≤
      128 * ((if c2 = true then 1 else 0) + (if (c4 && c0) = true then 1 else 0))) ∧
    (absInt (15 * (if (c0 || c1 || c2 || c3 || c4) = true then (-8 : Int) else 0) +
        (if c3 = true then -8 else 0) -
        15 * ((if c0 = true then -8 else 0) + (if c1 = true then -8 else 0) +
              (if c2 = true then -8 else 0) + (if c4 = true then -8 else 0))) ≤
      128 * ((if c3 = true then 1 else 0) + (if (c4 && c0) = true then 1 else 0))) ∧
    (absInt (15 * (if (c0 || c1 || c2 || c3 || c4) = true then (-8 : Int) else 0) +
        (if c4 = true then -8 else 0) -
        15 * ((if c0 = true then -8 else 0) + (if c1 = true then -8 else 0) +
              (if c2 = true then -8 else 0) + (if c3 = true then -8 else 0))) ≤
      128 * ((if c4 = true then 1 else 0) + (if (c4 && c0) = true then 1 else 0))) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp_all [absInt]

private theorem mem_cov_union (I J : Row3) (w : Nat)
    (hw : memNat w (unionRow3 I J) = true) : I.mem w = true ∨ J.mem w = true := by
  unfold unionRow3 at hw
  rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hw
  exact hw

private theorem countBoth_row3 (I J : Row3) (L : List Nat) :
    countBoth (fun w => I.mem w) (fun w => J.mem w) L =
    countBoth (fun w => memNat w I.toList) (fun w => memNat w J.toList) L := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp only [countBoth, ih, memNat_row3_toList]

private theorem memNat_swap12 (p q r w : Nat) : memNat w [q, p, r] = memNat w [p, q, r] := by
  simp only [memNat, Bool.or_false]; cases w == p <;> cases w == q <;> cases w == r <;> rfl

private theorem memNat_rot3 (p q r w : Nat) : memNat w [r, p, q] = memNat w [p, q, r] := by
  simp only [memNat, Bool.or_false]; cases w == p <;> cases w == q <;> cases w == r <;> rfl

theorem deltaW_two_two_bound {N a b c d : Nat} (hab : a < b) (hcd : c < d) :
    absInt (deltaW N (.two a b) (.two c d)) ≤ 8 * bInt (is4APDisjPairs a b c d = true) := by
  have hlen_le : (unionRow3 (.two a b) (.two c d)).length ≤ 4 := by
    have h := length_unionSorted_add_inter [a, b] [c, d] ⟨hab, trivial⟩ ⟨hcd, trivial⟩
    simp only [List.length_cons, List.length_nil] at h
    dsimp only [unionRow3, Row3.toList]; omega
  by_cases hlen4 : (unionRow3 (.two a b) (.two c d)).length = 4
  · have hcb : countBoth (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x)
        (unionRow3 (.two a b) (.two c d)) = 0 := by
      have h := length_unionSorted_add_inter [a, b] [c, d] ⟨hab, trivial⟩ ⟨hcd, trivial⟩
      simp only [List.length_cons, List.length_nil] at h
      rw [countBoth_row3]; dsimp only [unionRow3, Row3.toList] at hlen4 ⊢; omega
    match hU : unionRow3 (.two a b) (.two c d) with
    | [u0, u1, u2, u3] =>
      rw [hU] at hcb
      have hcov : ∀ w ∈ [u0, u1, u2, u3], (Row3.two a b).mem w = true ∨ (Row3.two c d).mem w = true := by
        intro w hw; apply mem_cov_union
        rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [memNat]
      have hdw : deltaW N (.two a b) (.two c d) =
          wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u0 *
          wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u1 *
          wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u2 *
          wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u3 *
          fPert N [u0, u1, u2, u3] := by
        unfold deltaW; rw [hU]
        exact chiEval_len4 _ _ _ u0 u1 u2 u3 (fun _ hS => fPert_len_le_3 N hS) hcov
      rw [hdw, (wTake_prod4_of_countBoth _ _ u0 u1 u2 u3).1 hcb, Int.one_mul]
      unfold fPert is4APDisjPairs; rw [hU]
      cases has4APList [u0, u1, u2, u3] <;> simp [absInt, bInt]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hU] at hlen4; simp at hlen4
  · have hz : deltaW N (.two a b) (.two c d) = 0 := by
      unfold deltaW
      exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => fPert_len_le_3 N (by omega))
    rw [hz, absInt_zero]
    have := bInt_nonneg (is4APDisjPairs a b c d = true); omega

def is23Ov1 (a b x y z : Nat) : Bool :=
  (unionRow3 (.two a b) (.three x y z)).length == 4 &&
  has4APList (unionRow3 (.two a b) (.three x y z))

theorem deltaW_two_three_bound {N a b x y z : Nat} (hab : a < b) (hxy : x < y) (hyz : y < z) :
    absInt (deltaW N (.two a b) (.three x y z)) ≤
    120 * bInt (is23Ov1 a b x y z = true) +
    8 * bInt (is5APList (unionRow3 (.two a b) (.three x y z)) = true) := by
  have hlen_le : (unionRow3 (.two a b) (.three x y z)).length ≤ 5 := by
    have h := length_unionSorted_add_inter [a, b] [x, y, z] ⟨hab, trivial⟩ ⟨hxy, hyz, trivial⟩
    simp only [List.length_cons, List.length_nil] at h
    dsimp only [unionRow3, Row3.toList]; omega
  have hcb_eq : countBoth (fun w => (Row3.two a b).mem w) (fun w => (Row3.three x y z).mem w)
      (unionRow3 (.two a b) (.three x y z)) + (unionRow3 (.two a b) (.three x y z)).length = 5 := by
    have h := length_unionSorted_add_inter [a, b] [x, y, z] ⟨hab, trivial⟩ ⟨hxy, hyz, trivial⟩
    simp only [List.length_cons, List.length_nil] at h
    rw [countBoth_row3]; dsimp only [unionRow3, Row3.toList]; omega
  have hss : StrictlySorted (unionRow3 (.two a b) (.three x y z)) :=
    strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
  match hU : unionRow3 (.two a b) (.three x y z) with
  | [] | [_] | [_, _] | [_, _, _] =>
    have hz : deltaW N (.two a b) (.three x y z) = 0 := by
      unfold deltaW; rw [hU]
      exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => fPert_len_le_3 N (by simp only [List.length_cons, List.length_nil] at hS; omega))
    rw [hz, absInt_zero]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (bInt_nonneg _)) (Int.mul_nonneg (by omega) (bInt_nonneg _))
  | [u0, u1, u2, u3] =>
    rw [hU] at hcb_eq
    have hcb1 : countBoth (fun w => (Row3.two a b).mem w) (fun w => (Row3.three x y z).mem w) [u0, u1, u2, u3] = 1 := by
      simp at hcb_eq; omega
    have hcov : ∀ w ∈ [u0, u1, u2, u3], (Row3.two a b).mem w = true ∨ (Row3.three x y z).mem w = true := by
      intro w hw; apply mem_cov_union
      rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [memNat]
    have hdw : deltaW N (.two a b) (.three x y z) = 15 * fPert N [u0, u1, u2, u3] := by
      unfold deltaW; rw [hU, chiEval_len4 _ _ _ u0 u1 u2 u3 (fun _ hS => fPert_len_le_3 N hS) hcov]
      have hprod := (wTake_prod4_of_countBoth (fun w => (Row3.two a b).mem w) (fun w => (Row3.three x y z).mem w) u0 u1 u2 u3).2.1 hcb1
      unfold wTake at hprod; rw [hprod]
    rw [hdw]; unfold fPert is23Ov1; rw [hU]
    have n2 := bInt_nonneg (is5APList [u0, u1, u2, u3] = true)
    cases has4APList [u0, u1, u2, u3] <;> simp [absInt, bInt] <;> omega
  | [u0, u1, u2, u3, u4] =>
    rw [hU] at hcb_eq hss
    obtain ⟨h01, h12, h23, h34, _⟩ := hss
    have hcb0 : countBoth (fun w => (Row3.two a b).mem w) (fun w => (Row3.three x y z).mem w) [u0, u1, u2, u3, u4] = 0 := by
      simp at hcb_eq; omega
    have hcov : ∀ w ∈ [u0, u1, u2, u3, u4], (Row3.two a b).mem w = true ∨ (Row3.three x y z).mem w = true := by
      intro w hw; apply mem_cov_union
      rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [memNat]
    have hwt : ∀ w ∈ [u0, u1, u2, u3, u4],
        wTake (fun t => (Row3.two a b).mem t) (fun t => (Row3.three x y z).mem t) w = 1 ∧
        wSkip (fun t => (Row3.two a b).mem t) (fun t => (Row3.three x y z).mem t) w = -1 := by
      intro w hw
      have hboth : ((Row3.two a b).mem w && (Row3.three x y z).mem w) = false := by
        simp only [countBoth] at hcb0
        have hb0 : ((Row3.two a b).mem u0 && (Row3.three x y z).mem u0) = false := by cases h : (Row3.two a b).mem u0 && (Row3.three x y z).mem u0 <;> simp_all
        have hb1 : ((Row3.two a b).mem u1 && (Row3.three x y z).mem u1) = false := by cases h : (Row3.two a b).mem u1 && (Row3.three x y z).mem u1 <;> simp_all
        have hb2 : ((Row3.two a b).mem u2 && (Row3.three x y z).mem u2) = false := by cases h : (Row3.two a b).mem u2 && (Row3.three x y z).mem u2 <;> simp_all
        have hb3 : ((Row3.two a b).mem u3 && (Row3.three x y z).mem u3) = false := by cases h : (Row3.two a b).mem u3 && (Row3.three x y z).mem u3 <;> simp_all
        have hb4 : ((Row3.two a b).mem u4 && (Row3.three x y z).mem u4) = false := by cases h : (Row3.two a b).mem u4 && (Row3.three x y z).mem u4 <;> simp_all
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
      simp [wTake, wSkip, hboth]
    have w0 := hwt u0 (by simp); have w1 := hwt u1 (by simp); have w2 := hwt u2 (by simp)
    have w3 := hwt u3 (by simp); have w4 := hwt u4 (by simp)
    have hdw : deltaW N (.two a b) (.three x y z) =
        fPert N [u0, u1, u2, u3, u4]
        - (fPert N [u1, u2, u3, u4] + fPert N [u0, u2, u3, u4] + fPert N [u0, u1, u3, u4] +
           fPert N [u0, u1, u2, u4] + fPert N [u0, u1, u2, u3]) := by
      unfold deltaW; rw [hU, chiEval_len5 _ _ _ u0 u1 u2 u3 u4 (fun _ hS => fPert_len_le_3 N hS) hcov,
          w0.1, w0.2, w1.1, w1.2, w2.1, w2.2, w3.1, w3.2, w4.1, w4.2]; omega
    have hf4 : ∀ S : List Nat, S.length = 4 → fPert N S = if has4APList S then -8 else 0 := by
      intro S hS; unfold fPert; rw [hS]; simp
    have hf5 : fPert N [u0, u1, u2, u3, u4] = if has4APList [u0, u1, u2, u3, u4] then -8 else 0 := by
      unfold fPert; simp
    rw [hdw, hf5, hf4 [u1,u2,u3,u4] rfl, hf4 [u0,u2,u3,u4] rfl, hf4 [u0,u1,u3,u4] rfl,
        hf4 [u0,u1,u2,u4] rfl, hf4 [u0,u1,u2,u3] rfl,
        has4APList_len5 h01 h12 h23 h34,
        has4APList_len4 h12 h23 h34, has4APList_len4 (by omega) h23 h34,
        has4APList_len4 h01 (by omega) h34, has4APList_len4 h01 h12 (by omega),
        has4APList_len4 h01 h12 h23]
    have hfb := five_disj_bound _ _ _ _ _ (five_set_4ap_exclusivity h01 h12 h23 h34)
    have h5eq : (if (is4AP4 u0 u1 u2 u3 && is4AP4 u1 u2 u3 u4) = true then (1 : Int) else 0) =
        bInt (is5APList [u0, u1, u2, u3, u4] = true) := by
      cases h : (is4AP4 u0 u1 u2 u3 && is4AP4 u1 u2 u3 u4) <;> simp [bInt, is5APList, is5AP5, h]
    rw [h5eq] at hfb
    have n1 := bInt_nonneg (is23Ov1 a b x y z = true)
    exact Int.le_trans hfb (by omega)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hU] at hlen_le; simp at hlen_le

def is33Ov2 (a b c x y z : Nat) : Bool :=
  (unionRow3 (.three a b c) (.three x y z)).length == 4 &&
  has4APList (unionRow3 (.three a b c) (.three x y z))

def is33Ov1Drop (a b c x y z : Nat) : Prop :=
  (unionRow3 (.three a b c) (.three x y z)).length = 5 ∧
  ((a = x ∧ is4AP22U b c y z = true) ∨ (a = y ∧ is4AP22U b c x z = true) ∨ (a = z ∧ is4AP22U b c x y = true) ∨
   (b = x ∧ is4AP22U a c y z = true) ∨ (b = y ∧ is4AP22U a c x z = true) ∨ (b = z ∧ is4AP22U a c x y = true) ∨
   (c = x ∧ is4AP22U a b y z = true) ∨ (c = y ∧ is4AP22U a b x z = true) ∨ (c = z ∧ is4AP22U a b x y = true))

instance instDecidableIs33Ov1Drop (a b c x y z : Nat) : Decidable (is33Ov1Drop a b c x y z) := by
  unfold is33Ov1Drop; infer_instance

theorem deltaW_three_three_len4_bound {N a b c x y z : Nat}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hlen4 : (unionRow3 (.three a b c) (.three x y z)).length = 4) :
    absInt (deltaW N (.three a b c) (.three x y z)) ≤ 1800 * bInt (is33Ov2 a b c x y z = true) := by
  have hcb_eq : countBoth (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w)
      (unionRow3 (.three a b c) (.three x y z)) = 2 := by
    have h := length_unionSorted_add_inter [a, b, c] [x, y, z] ⟨hab, hbc, trivial⟩ ⟨hxy, hyz, trivial⟩
    simp only [List.length_cons, List.length_nil] at h
    rw [countBoth_row3]; dsimp only [unionRow3, Row3.toList] at hlen4 ⊢; omega
  match hU : unionRow3 (.three a b c) (.three x y z) with
  | [u0, u1, u2, u3] =>
    rw [hU] at hcb_eq
    have hcov : ∀ w ∈ [u0, u1, u2, u3], (Row3.three a b c).mem w = true ∨ (Row3.three x y z).mem w = true := by
      intro w hw; apply mem_cov_union
      rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [memNat]
    have hdw : deltaW N (.three a b c) (.three x y z) = 225 * fPert N [u0, u1, u2, u3] := by
      unfold deltaW; rw [hU, chiEval_len4 _ _ _ u0 u1 u2 u3 (fun _ hS => fPert_len_le_3 N hS) hcov]
      have hprod := (wTake_prod4_of_countBoth (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 u1 u2 u3).2.2 hcb_eq
      unfold wTake at hprod; rw [hprod]
    rw [hdw]; unfold fPert is33Ov2; rw [hU]
    cases has4APList [u0, u1, u2, u3] <;> simp [absInt, bInt]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hU] at hlen4; simp at hlen4

theorem deltaW_three_three_len5_bound {N a b c x y z : Nat}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hlen5 : (unionRow3 (.three a b c) (.three x y z)).length = 5) :
    absInt (deltaW N (.three a b c) (.three x y z)) ≤
    128 * (bInt (is33Ov1Drop a b c x y z) + bInt (is5APList (unionRow3 (.three a b c) (.three x y z)) = true)) := by
  have hcb1 : countBoth (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w)
      (unionRow3 (.three a b c) (.three x y z)) = 1 := by
    have h := length_unionSorted_add_inter [a, b, c] [x, y, z] ⟨hab, hbc, trivial⟩ ⟨hxy, hyz, trivial⟩
    simp only [List.length_cons, List.length_nil] at h
    rw [countBoth_row3]; dsimp only [unionRow3, Row3.toList] at hlen5 ⊢; omega
  have hss : StrictlySorted (unionRow3 (.three a b c) (.three x y z)) :=
    strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
  match hU : unionRow3 (.three a b c) (.three x y z) with
  | [u0, u1, u2, u3, u4] =>
    rw [hU] at hcb1 hss
    obtain ⟨h01, h12, h23, h34, _⟩ := hss
    have hcov : ∀ w ∈ [u0, u1, u2, u3, u4], (Row3.three a b c).mem w = true ∨ (Row3.three x y z).mem w = true := by
      intro w hw; apply mem_cov_union
      rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [memNat]
    -- Helper: if u is the unique overlap in [u0..u4] and the other 4 elements form a 4-AP, then is33Ov1Drop holds!
    have hdrop : ∀ u v0 v1 v2 v3 : Nat,
        v0 < v1 → v1 < v2 → v2 < v3 → is4AP4 v0 v1 v2 v3 = true →
        ((Row3.three a b c).mem u && (Row3.three x y z).mem u) = true →
        (∀ w, memNat w [u, v0, v1, v2, v3] = memNat w [u0, u1, u2, u3, u4]) →
        u ≠ v0 → u ≠ v1 → u ≠ v2 → u ≠ v3 →
        is33Ov1Drop a b c x y z := by
      intro u v0 v1 v2 v3 hv01 hv12 hv23 hv4 hboth hmem nu0 nu1 nu2 nu3
      refine ⟨hlen5, ?_⟩
      obtain ⟨t, s, hs_pos, h4eq⟩ :=
        (is4APList_len4_iff (show StrictlySorted [v0, v1, v2, v3] from ⟨hv01, hv12, hv23, trivial⟩) rfl).mp
          (by rw [has4APList_len4 hv01 hv12 hv23]; exact hv4)
      have hboth' : (a = u ∨ b = u ∨ c = u) ∧ (x = u ∨ y = u ∨ z = u) := by
        simp only [Bool.and_eq_true, Row3.mem, Bool.or_eq_true, beq_iff_eq] at hboth; omega
      have hmk : ∀ p1 p2 q1 q2 : Nat,
          p1 ≠ p2 → q1 ≠ q2 →
          (∀ w, memNat w [u, p1, p2] = memNat w [a, b, c]) →
          (∀ w, memNat w [u, q1, q2] = memNat w [x, y, z]) →
          u ≠ p1 → u ≠ p2 → u ≠ q1 → u ≠ q2 →
          is4AP22U p1 p2 q1 q2 = true := by
        intro p1 p2 q1 q2 hp hq hma hmx nup1 nup2 nuq1 nuq2
        apply is4AP22U_of_4ap hs_pos hp hq
        intro w
        rw [← h4eq]
        have huU : ∀ w', memNat w' [u0, u1, u2, u3, u4] = (memNat w' [a, b, c] || memNat w' [x, y, z]) := by
          intro w'; rw [← hU]; unfold unionRow3; rw [memNat_unionSorted]; rfl
        have hm' := hmem w; rw [huU w, ← hma w, ← hmx w] at hm'
        by_cases hwu : w = u
        · subst hwu
          have fl : memNat w [p1, p2, q1, q2] = false := by
            simp only [memNat, Bool.or_false, beq_false_of_ne nup1, beq_false_of_ne nup2,
              beq_false_of_ne nuq1, beq_false_of_ne nuq2]
          have fr : memNat w [v0, v1, v2, v3] = false := by
            simp only [memNat, Bool.or_false, beq_false_of_ne nu0, beq_false_of_ne nu1,
              beq_false_of_ne nu2, beq_false_of_ne nu3]
          rw [fl, fr]
        · have hbu : (w == u) = false := beq_false_of_ne hwu
          simp only [memNat, hbu, Bool.false_or, Bool.or_false, Bool.or_assoc] at hm' ⊢
          exact hm'.symm
      rcases hboth'.1 with ha' | hb' | hc' <;> rcases hboth'.2 with hx' | hy' | hz'
      · subst ha'; subst hx'; left; exact ⟨rfl, hmk b c y z (by omega) (by omega) (fun _ => rfl) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega)⟩
      · subst ha'; subst hy'; right; left; exact ⟨rfl, hmk b c x z (by omega) (by omega) (fun _ => rfl) (memNat_swap12 x _ z) (by omega) (by omega) (by omega) (by omega)⟩
      · subst ha'; subst hz'; right; right; left; exact ⟨rfl, hmk b c x y (by omega) (by omega) (fun _ => rfl) (memNat_rot3 x y _) (by omega) (by omega) (by omega) (by omega)⟩
      · subst hb'; subst hx'; right; right; right; left; exact ⟨rfl, hmk a c y z (by omega) (by omega) (memNat_swap12 a _ c) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega)⟩
      · subst hb'; subst hy'; right; right; right; right; left; exact ⟨rfl, hmk a c x z (by omega) (by omega) (memNat_swap12 a _ c) (memNat_swap12 x _ z) (by omega) (by omega) (by omega) (by omega)⟩
      · subst hb'; subst hz'; right; right; right; right; right; left; exact ⟨rfl, hmk a c x y (by omega) (by omega) (memNat_swap12 a _ c) (memNat_rot3 x y _) (by omega) (by omega) (by omega) (by omega)⟩
      · subst hc'; subst hx'; right; right; right; right; right; right; left; exact ⟨rfl, hmk a b y z (by omega) (by omega) (memNat_rot3 a b _) (fun _ => rfl) (by omega) (by omega) (by omega) (by omega)⟩
      · subst hc'; subst hy'; right; right; right; right; right; right; right; left; exact ⟨rfl, hmk a b x z (by omega) (by omega) (memNat_rot3 a b _) (memNat_swap12 x _ z) (by omega) (by omega) (by omega) (by omega)⟩
      · subst hc'; subst hz'; right; right; right; right; right; right; right; right; exact ⟨rfl, hmk a b x y (by omega) (by omega) (memNat_rot3 a b _) (memNat_rot3 x y _) (by omega) (by omega) (by omega) (by omega)⟩
    have hdw : deltaW N (.three a b c) (.three x y z) =
        wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 *
        wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u1 *
        wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u2 *
        wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u3 *
        wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u4 * fPert N [u0, u1, u2, u3, u4]
        + wSkip (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u1 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u2 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u3 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u4 * fPert N [u1, u2, u3, u4]
        + wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 *
          wSkip (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u1 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u2 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u3 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u4 * fPert N [u0, u2, u3, u4]
        + wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u1 *
          wSkip (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u2 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u3 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u4 * fPert N [u0, u1, u3, u4]
        + wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u1 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u2 *
          wSkip (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u3 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u4 * fPert N [u0, u1, u2, u4]
        + wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u0 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u1 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u2 *
          wTake (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u3 *
          wSkip (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) u4 * fPert N [u0, u1, u2, u3] := by
      unfold deltaW; rw [hU]
      exact chiEval_len5 _ _ _ u0 u1 u2 u3 u4 (fun _ hS => fPert_len_le_3 N hS) hcov
    have hf4 : ∀ S : List Nat, S.length = 4 → fPert N S = if has4APList S then -8 else 0 := by
      intro S hS; unfold fPert; rw [hS]; simp
    have hf5 : fPert N [u0, u1, u2, u3, u4] = if has4APList [u0, u1, u2, u3, u4] then -8 else 0 := by
      unfold fPert; simp
    rw [hdw, hf5, hf4 [u1,u2,u3,u4] rfl, hf4 [u0,u2,u3,u4] rfl, hf4 [u0,u1,u3,u4] rfl,
        hf4 [u0,u1,u2,u4] rfl, hf4 [u0,u1,u2,u3] rfl,
        has4APList_len5 h01 h12 h23 h34,
        has4APList_len4 h12 h23 h34, has4APList_len4 (by omega) h23 h34,
        has4APList_len4 h01 (by omega) h34, has4APList_len4 h01 h12 (by omega),
        has4APList_len4 h01 h12 h23]
    have hfb := five_ov1_bound _ _ _ _ _ (five_set_4ap_exclusivity h01 h12 h23 h34)
    simp only [countBoth] at hcb1
    unfold wTake wSkip
    have hcase5 : ∀ (q0 q1 q2 q3 q4 : Bool),
        (if q0 = true then 1 else 0) + ((if q1 = true then 1 else 0) + ((if q2 = true then 1 else 0) +
          ((if q3 = true then 1 else 0) + ((if q4 = true then 1 else 0) + 0)))) = 1 →
        (q0 = true ∧ q1 = false ∧ q2 = false ∧ q3 = false ∧ q4 = false) ∨
        (q0 = false ∧ q1 = true ∧ q2 = false ∧ q3 = false ∧ q4 = false) ∨
        (q0 = false ∧ q1 = false ∧ q2 = true ∧ q3 = false ∧ q4 = false) ∨
        (q0 = false ∧ q1 = false ∧ q2 = false ∧ q3 = true ∧ q4 = false) ∨
        (q0 = false ∧ q1 = false ∧ q2 = false ∧ q3 = false ∧ q4 = true) := by
      intro q0 q1 q2 q3 q4 hq
      cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;> simp_all
    have h5eq : (if (is4AP4 u0 u1 u2 u3 && is4AP4 u1 u2 u3 u4) = true then (1 : Int) else 0) =
        bInt (is5APList [u0, u1, u2, u3, u4] = true) := by
      cases h : (is4AP4 u0 u1 u2 u3 && is4AP4 u1 u2 u3 u4) <;> simp [bInt, is5APList, is5AP5, h]
    rcases hcase5 _ _ _ _ _ hcb1 with
      ⟨b0, b1, b2, b3, b4⟩ | ⟨b0, b1, b2, b3, b4⟩ | ⟨b0, b1, b2, b3, b4⟩ |
      ⟨b0, b1, b2, b3, b4⟩ | ⟨b0, b1, b2, b3, b4⟩
    · rw [b0, b1, b2, b3, b4]
      have hdrop_le : (if is4AP4 u1 u2 u3 u4 = true then (1 : Int) else 0) ≤ bInt (is33Ov1Drop a b c x y z) := by
        cases c0 : is4AP4 u1 u2 u3 u4
        · simpa using bInt_nonneg (is33Ov1Drop a b c x y z)
        · rw [ite_eq_left rfl, bInt_pos (hdrop u0 u1 u2 u3 u4 h12 h23 h34 c0 b0 (fun _ => rfl) (by omega) (by omega) (by omega) (by omega))]; omega
      have hle := hfb.1; clear hfb
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.mul_one]
      have heq : 15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u3 = true then -8 else 0) =
          15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) -
          15 * ((if is4AP4 u0 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
                (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u2 u3 = true then -8 else 0)) := by omega
      rw [heq]; rw [h5eq] at hle; exact Int.le_trans hle (by omega)
    · rw [b0, b1, b2, b3, b4]
      have hdrop_le : (if is4AP4 u0 u2 u3 u4 = true then (1 : Int) else 0) ≤ bInt (is33Ov1Drop a b c x y z) := by
        cases c1 : is4AP4 u0 u2 u3 u4
        · simpa using bInt_nonneg (is33Ov1Drop a b c x y z)
        · rw [ite_eq_left rfl, bInt_pos (hdrop u1 u0 u2 u3 u4 (by omega) h23 h34 c1 b1 (fun w => by simp only [memNat, Bool.or_false]; cases w == u1 <;> cases w == u0 <;> rfl) (by omega) (by omega) (by omega) (by omega))]; omega
      have hle := hfb.2.1; clear hfb
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.mul_one]
      have heq : 15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          -1 * 15 * (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) +
          (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u3 = true then -8 else 0) =
          15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) -
          15 * ((if is4AP4 u1 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
                (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u2 u3 = true then -8 else 0)) := by omega
      rw [heq]; rw [h5eq] at hle; exact Int.le_trans hle (by omega)
    · rw [b0, b1, b2, b3, b4]
      have hdrop_le : (if is4AP4 u0 u1 u3 u4 = true then (1 : Int) else 0) ≤ bInt (is33Ov1Drop a b c x y z) := by
        cases c2 : is4AP4 u0 u1 u3 u4
        · simpa using bInt_nonneg (is33Ov1Drop a b c x y z)
        · rw [ite_eq_left rfl, bInt_pos (hdrop u2 u0 u1 u3 u4 h01 (by omega) h34 c2 b2 (fun w => by simp only [memNat, Bool.or_false]; cases w == u2 <;> cases w == u0 <;> cases w == u1 <;> rfl) (by omega) (by omega) (by omega) (by omega))]; omega
      have hle := hfb.2.2.1; clear hfb
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.mul_one]
      have heq : 15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          -1 * 15 * (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) +
          -1 * 15 * (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
          (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u3 = true then -8 else 0) =
          15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) -
          15 * ((if is4AP4 u1 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
                (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u2 u3 = true then -8 else 0)) := by omega
      rw [heq]; rw [h5eq] at hle; exact Int.le_trans hle (by omega)
    · rw [b0, b1, b2, b3, b4]
      have hdrop_le : (if is4AP4 u0 u1 u2 u4 = true then (1 : Int) else 0) ≤ bInt (is33Ov1Drop a b c x y z) := by
        cases c3 : is4AP4 u0 u1 u2 u4
        · simpa using bInt_nonneg (is33Ov1Drop a b c x y z)
        · rw [ite_eq_left rfl, bInt_pos (hdrop u3 u0 u1 u2 u4 h01 h12 (by omega) c3 b3 (fun w => by simp only [memNat, Bool.or_false]; cases w == u3 <;> cases w == u0 <;> cases w == u1 <;> cases w == u2 <;> rfl) (by omega) (by omega) (by omega) (by omega))]; omega
      have hle := hfb.2.2.2.1; clear hfb
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.mul_one]
      have heq : 15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          -1 * 15 * (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) +
          -1 * 15 * (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
          -1 * 15 * (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
          (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) +
          15 * -1 * (if is4AP4 u0 u1 u2 u3 = true then -8 else 0) =
          15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) -
          15 * ((if is4AP4 u1 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
                (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u2 u3 = true then -8 else 0)) := by omega
      rw [heq]; rw [h5eq] at hle; exact Int.le_trans hle (by omega)
    · rw [b0, b1, b2, b3, b4]
      have hdrop_le : (if is4AP4 u0 u1 u2 u3 = true then (1 : Int) else 0) ≤ bInt (is33Ov1Drop a b c x y z) := by
        cases c4 : is4AP4 u0 u1 u2 u3
        · simpa using bInt_nonneg (is33Ov1Drop a b c x y z)
        · rw [ite_eq_left rfl, bInt_pos (hdrop u4 u0 u1 u2 u3 h01 h12 h23 c4 b4 (fun w => by simp only [memNat, Bool.or_false]; cases w == u4 <;> cases w == u0 <;> cases w == u1 <;> cases w == u2 <;> cases w == u3 <;> rfl) (by omega) (by omega) (by omega) (by omega))]; omega
      have hle := hfb.2.2.2.2; clear hfb
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.mul_one]
      have heq : 15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          -1 * 15 * (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) +
          -1 * 15 * (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
          -1 * 15 * (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) +
          -1 * 15 * (if is4AP4 u0 u1 u2 u4 = true then -8 else 0) +
          (if is4AP4 u0 u1 u2 u3 = true then -8 else 0) =
          15 * (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then (-8 : Int) else 0) +
          (if is4AP4 u0 u1 u2 u3 = true then -8 else 0) -
          15 * ((if is4AP4 u1 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) +
                (if is4AP4 u0 u1 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u2 u4 = true then -8 else 0)) := by omega
      rw [heq]; rw [h5eq] at hle; exact Int.le_trans hle (by omega)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hU] at hlen5; simp at hlen5

/-! ## Section 3: Universal N-Independent Row-Sum Bounds (All N : Nat) -/

private theorem ite_bInt_nonneg (P Q : Prop) [Decidable P] [Decidable Q] :
    0 ≤ (if P then bInt Q else 0) := by
  by_cases h : P
  · rw [ite_eq_left h]; exact bInt_nonneg Q
  · rw [ite_eq_right h]; exact Int.le_refl 0

private theorem countBoth_eq_zero_of_disj (A B : List Nat)
    (h : ∀ w, memNat w A = true → memNat w B = false) (L : List Nat) :
    countBoth (fun w => memNat w A) (fun w => memNat w B) L = 0 := by
  induction L with
  | nil => rfl
  | cons u us ih =>
    simp only [countBoth, ih]
    by_cases h1 : memNat u A = true
    · simp only [h1, h u h1]; rfl
    · simp only [Bool.eq_false_iff.mpr h1]; rfl

private theorem countBoth_le_one_of_unique (A B : List Nat) (k : Nat)
    (h : ∀ w, memNat w A = true → memNat w B = true → w = k) {L : List Nat} (hL : StrictlySorted L) :
    countBoth (fun w => memNat w A) (fun w => memNat w B) L ≤ 1 := by
  induction L with
  | nil => simp [countBoth]
  | cons u us ih =>
    have hus : StrictlySorted us := by cases us with | nil => trivial | cons _ _ => exact hL.2
    have hlt_all : ∀ v, memNat v us = true → u < v := by
      intro v hv
      have aux : ∀ (a : Nat) (xs : List Nat), StrictlySorted (a :: xs) → memNat v xs = true → a < v := by
        intro a xs
        induction xs generalizing a with
        | nil => intro _ hm; simp [memNat] at hm
        | cons w ws ihw =>
          intro hss hm
          simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
          rcases hm with rfl | hm'
          · exact hss.1
          · exact Nat.lt_trans hss.1 (ihw w hss.2 hm')
      exact aux u us hL hv
    simp only [countBoth]
    by_cases hboth : (memNat u A && memNat u B) = true
    · rw [ite_eq_left hboth]
      have hba := Bool.and_eq_true _ _ |>.mp hboth
      have huk : u = k := h u hba.1 hba.2
      have hz : ∀ M, (∀ v, memNat v M = true → u < v) →
          countBoth (fun w => memNat w A) (fun w => memNat w B) M = 0 := by
        intro M hM; induction M with
        | nil => rfl
        | cons v vs ihv =>
          have huv := hM v (by simp [memNat])
          have hfb : (memNat v A && memNat v B) = false := by
            by_cases h1 : memNat v A = true
            · by_cases h2 : memNat v B = true
              · have := h v h1 h2; omega
              · rw [Bool.eq_false_iff.mpr h2, Bool.and_false]
            · rw [Bool.eq_false_iff.mpr h1, Bool.false_and]
          simp only [countBoth, hfb, Bool.false_eq_true, ite_false, Nat.zero_add]
          exact ihv (fun w hw => hM w (by simp [memNat, hw]))
      rw [hz us hlt_all]; decide
    · rw [ite_eq_right hboth]; have := ih hus; omega

private theorem pigeon4_3 {v0 v1 v2 v3 x y z : Nat}
    (n01 : v0 ≠ v1) (n02 : v0 ≠ v2) (n03 : v0 ≠ v3)
    (n12 : v1 ≠ v2) (n13 : v1 ≠ v3) (n23 : v2 ≠ v3)
    (m0 : v0 = x ∨ v0 = y ∨ v0 = z) (m1 : v1 = x ∨ v1 = y ∨ v1 = z)
    (m2 : v2 = x ∨ v2 = y ∨ v2 = z) (m3 : v3 = x ∨ v3 = y ∨ v3 = z) : False := by
  by_cases h0x : v0 = x
  · have : v1 = y ∨ v1 = z := by omega
    have : v2 = y ∨ v2 = z := by omega
    have : v3 = y ∨ v3 = z := by omega
    omega
  · by_cases h1x : v1 = x
    · have : v0 = y ∨ v0 = z := by omega
      have : v2 = y ∨ v2 = z := by omega
      have : v3 = y ∨ v3 = z := by omega
      omega
    · by_cases h2x : v2 = x
      · have : v0 = y ∨ v0 = z := by omega
        have : v1 = y ∨ v1 = z := by omega
        have : v3 = y ∨ v3 = z := by omega
        omega
      · have : v0 = y ∨ v0 = z := by omega
        have : v1 = y ∨ v1 = z := by omega
        have : v2 = y ∨ v2 = z := by omega
        omega

private theorem mem4_eq_of_distinct (p s v0 v1 v2 v3 : Nat)
    (n01 : v0 ≠ v1) (n02 : v0 ≠ v2) (n03 : v0 ≠ v3)
    (n12 : v1 ≠ v2) (n13 : v1 ≠ v3) (n23 : v2 ≠ v3)
    (m0 : memNat v0 [p, p + s, p + 2 * s, p + 3 * s] = true)
    (m1 : memNat v1 [p, p + s, p + 2 * s, p + 3 * s] = true)
    (m2 : memNat v2 [p, p + s, p + 2 * s, p + 3 * s] = true)
    (m3 : memNat v3 [p, p + s, p + 2 * s, p + 3 * s] = true) :
    ∀ w, memNat w [v0, v1, v2, v3] = memNat w [p, p + s, p + 2 * s, p + 3 * s] := by
  simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m0 m1 m2 m3
  intro w
  have hbi : memNat w [v0, v1, v2, v3] = true ↔ memNat w [p, p + s, p + 2 * s, p + 3 * s] = true := by
    simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · intro hw
      by_cases hhit : w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3
      · exact hhit
      · exfalso
        have n0 : v0 ≠ w := fun e => hhit (Or.inl e.symm)
        have n1 : v1 ≠ w := fun e => hhit (Or.inr (Or.inl e.symm))
        have n2 : v2 ≠ w := fun e => hhit (Or.inr (Or.inr (Or.inl e.symm)))
        have n3 : v3 ≠ w := fun e => hhit (Or.inr (Or.inr (Or.inr e.symm)))
        rcases hw with rfl | rfl | rfl | rfl
        · exact pigeon4_3 n01 n02 n03 n12 n13 n23 (m0.resolve_left n0) (m1.resolve_left n1) (m2.resolve_left n2) (m3.resolve_left n3)
        · exact pigeon4_3 n01 n02 n03 n12 n13 n23
            (m0.elim Or.inl (fun h => Or.inr (h.resolve_left n0)))
            (m1.elim Or.inl (fun h => Or.inr (h.resolve_left n1)))
            (m2.elim Or.inl (fun h => Or.inr (h.resolve_left n2)))
            (m3.elim Or.inl (fun h => Or.inr (h.resolve_left n3)))
        · exact pigeon4_3 n01 n02 n03 n12 n13 n23
            (m0.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_left n0)))))
            (m1.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_left n1)))))
            (m2.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_left n2)))))
            (m3.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_left n3)))))
        · exact pigeon4_3 n01 n02 n03 n12 n13 n23
            (m0.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_right n0)))))
            (m1.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_right n1)))))
            (m2.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_right n2)))))
            (m3.elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => Or.inr (Or.inr (h.resolve_right n3)))))
  cases hL : memNat w [v0, v1, v2, v3] <;> cases hR : memNat w [p, p + s, p + 2 * s, p + 3 * s]
  · rfl
  · exact absurd (hbi.mpr hR) (by rw [hL]; decide)
  · exact absurd (hbi.mp hL) (by rw [hR]; decide)
  · rfl

private theorem count6_4ap_ge_4 (p s e0 e1 e2 e3 e4 e5 : Nat) (hs : 0 < s)
    (hsub : ∀ w, memNat w [p, p + s, p + 2 * s, p + 3 * s] = true →
      w = e0 ∨ w = e1 ∨ w = e2 ∨ w = e3 ∨ w = e4 ∨ w = e5) :
    (if memNat e0 [p, p + s, p + 2 * s, p + 3 * s] then 1 else 0) +
    (if memNat e1 [p, p + s, p + 2 * s, p + 3 * s] then 1 else 0) +
    (if memNat e2 [p, p + s, p + 2 * s, p + 3 * s] then 1 else 0) +
    (if memNat e3 [p, p + s, p + 2 * s, p + 3 * s] then 1 else 0) +
    (if memNat e4 [p, p + s, p + 2 * s, p + 3 * s] then 1 else 0) +
    (if memNat e5 [p, p + s, p + 2 * s, p + 3 * s] then 1 else 0) ≥ 4 := by
  let F := [p, p + s, p + 2 * s, p + 3 * s]
  let m (e : Nat) : Nat := if memNat e F then 1 else 0
  change m e0 + m e1 + m e2 + m e3 + m e4 + m e5 ≥ 4
  have h0 := hsub p (by simp [memNat])
  have h1 := hsub (p + s) (by simp [memNat])
  have h2 := hsub (p + 2 * s) (by simp [memNat])
  have h3 := hsub (p + 3 * s) (by simp [memNat])
  have hit : ∀ w, w = p ∨ w = p + s ∨ w = p + 2 * s ∨ w = p + 3 * s → m w = 1 := by
    intro w hw; rcases hw with rfl | rfl | rfl | rfl <;> simp [m, F, memNat]
  let posOf (val : Nat) : Nat :=
    if val = e0 then 0 else if val = e1 then 1 else if val = e2 then 2
    else if val = e3 then 3 else if val = e4 then 4 else 5
  let atE (v : Nat) : Nat := match v with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | _ => e5
  have hpos : ∀ val, val = e0 ∨ val = e1 ∨ val = e2 ∨ val = e3 ∨ val = e4 ∨ val = e5 →
      posOf val < 6 ∧ atE (posOf val) = val := by
    intro val hv; unfold posOf
    by_cases c0 : val = e0
    · rw [ite_eq_left c0]; exact ⟨by omega, c0.symm⟩
    · rw [ite_eq_right c0]; by_cases c1 : val = e1
      · rw [ite_eq_left c1]; exact ⟨by omega, c1.symm⟩
      · rw [ite_eq_right c1]; by_cases c2 : val = e2
        · rw [ite_eq_left c2]; exact ⟨by omega, c2.symm⟩
        · rw [ite_eq_right c2]; by_cases c3 : val = e3
          · rw [ite_eq_left c3]; exact ⟨by omega, c3.symm⟩
          · rw [ite_eq_right c3]; by_cases c4 : val = e4
            · rw [ite_eq_left c4]; exact ⟨by omega, c4.symm⟩
            · rw [ite_eq_right c4]; exact ⟨by omega, by dsimp only [atE]; rcases hv with h | h | h | h | h | h <;> (try exact absurd h ‹_›); exact h.symm⟩
  have p0 := hpos p h0; have p1 := hpos (p + s) h1
  have p2 := hpos (p + 2 * s) h2; have p3 := hpos (p + 3 * s) h3
  let i0 := posOf p; let i1 := posOf (p + s); let i2 := posOf (p + 2 * s); let i3 := posOf (p + 3 * s)
  have n01 : i0 ≠ i1 := fun e => by have h := congrArg atE e; rw [p0.2, p1.2] at h; omega
  have n02 : i0 ≠ i2 := fun e => by have h := congrArg atE e; rw [p0.2, p2.2] at h; omega
  have n03 : i0 ≠ i3 := fun e => by have h := congrArg atE e; rw [p0.2, p3.2] at h; omega
  have n12 : i1 ≠ i2 := fun e => by have h := congrArg atE e; rw [p1.2, p2.2] at h; omega
  have n13 : i1 ≠ i3 := fun e => by have h := congrArg atE e; rw [p1.2, p3.2] at h; omega
  have n23 : i2 ≠ i3 := fun e => by have h := congrArg atE e; rw [p2.2, p3.2] at h; omega
  have mi0 : m (atE i0) = 1 := by rw [p0.2]; exact hit p (Or.inl rfl)
  have mi1 : m (atE i1) = 1 := by rw [p1.2]; exact hit (p + s) (Or.inr (Or.inl rfl))
  have mi2 : m (atE i2) = 1 := by rw [p2.2]; exact hit (p + 2 * s) (Or.inr (Or.inr (Or.inl rfl)))
  have mi3 : m (atE i3) = 1 := by rw [p3.2]; exact hit (p + 3 * s) (Or.inr (Or.inr (Or.inr rfl)))
  have g_at : ∀ v : Nat, m (atE v) ≥
      (if i0 = v then 1 else 0) + (if i1 = v then 1 else 0) +
      (if i2 = v then 1 else 0) + (if i3 = v then 1 else 0) := by
    intro v
    by_cases c0 : i0 = v
    · rw [ite_eq_left c0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ← c0]; omega
    · by_cases c1 : i1 = v
      · rw [ite_eq_right c0, ite_eq_left c1, ite_eq_right (by omega), ite_eq_right (by omega), ← c1]; omega
      · by_cases c2 : i2 = v
        · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega), ← c2]; omega
        · by_cases c3 : i3 = v
          · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, ← c3]; omega
          · rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]; omega
  have g0 := g_at 0; have g1 := g_at 1; have g2 := g_at 2
  have g3 := g_at 3; have g4 := g_at 4; have g5 := g_at 5
  simp only [atE] at g0 g1 g2 g3 g4 g5
  have sumk : ∀ v, v < 6 → (if v = 0 then 1 else 0) + (if v = 1 then 1 else 0) + (if v = 2 then 1 else 0) +
      (if v = 3 then 1 else 0) + (if v = 4 then 1 else 0) + (if v = 5 then 1 else 0) = 1 := by
    intro v hv
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => omega
  have s0 := sumk i0 p0.1; have s1 := sumk i1 p1.1; have s2 := sumk i2 p2.1; have s3 := sumk i3 p3.1
  omega

theorem rowSum_22_le_48 {N a b : Nat} (hab : a < b) :
    sumPairs N (fun c d => absInt (deltaW N (.two a b) (.two c d))) ≤ 48 := by
  have h1 := sumPairs_le (N := N) (fun c d hcd _ => deltaW_two_two_bound (N := N) hab hcd)
  rw [sumPairs_mul_left] at h1
  have h2 := sumPairs_is4APDisjPairs_le_6 (N := N) hab
  omega

theorem rowSum_23_le_1520 {N a b : Nat} (hab : a < b) :
    sumTriples N (fun x y z => absInt (deltaW N (.two a b) (.three x y z))) ≤ 1520 := by
  have hpt := sumTriples_le (N := N) (fun x y z hxy hyz _ => deltaW_two_three_bound (N := N) hab hxy hyz)
  rw [sumTriples_add_fn, sumTriples_mul_left, sumTriples_mul_left] at hpt
  -- Bound sumTriples of is23Ov1 a b x y z by 12 = 2 * 6!
  have hov1 : sumTriples N (fun x y z => bInt (is23Ov1 a b x y z = true)) ≤ 12 := by
    have hcov : ∀ x y z, x < y → y < z → z < N →
        bInt (is23Ov1 a b x y z = true) ≤
        ((if x = a then bInt (is4AP22U a b y z = true) else 0) +
         (if y = a then bInt (is4AP22U a b x z = true) else 0) +
         (if z = a then bInt (is4AP22U a b x y = true) else 0)) +
        ((if x = b then bInt (is4AP22U a b y z = true) else 0) +
         (if y = b then bInt (is4AP22U a b x z = true) else 0) +
         (if z = b then bInt (is4AP22U a b x y = true) else 0)) := by
      intro x y z hxy hyz _
      by_cases h4 : is23Ov1 a b x y z = true
      · rw [bInt_pos h4]
        simp only [is23Ov1, Bool.and_eq_true, beq_iff_eq] at h4
        have hss : StrictlySorted (unionRow3 (.two a b) (.three x y z)) :=
          strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
        obtain ⟨t, s, hs_pos, hU⟩ := (is4APList_len4_iff hss h4.1).mp h4.2
        have hcb : countBoth (fun w => memNat w [a, b]) (fun w => memNat w [x, y, z])
            (unionSorted [a, b] [x, y, z]) = 1 := by
          have hl := length_unionSorted_add_inter [a, b] [x, y, z] ⟨hab, trivial⟩ ⟨hxy, hyz, trivial⟩
          simp only [List.length_cons, List.length_nil] at hl
          dsimp only [unionRow3, Row3.toList] at h4; omega
        have ha_or_b : (memNat a [x, y, z] = true ∧ memNat b [x, y, z] = false) ∨
            (memNat b [x, y, z] = true ∧ memNat a [x, y, z] = false) := by
          cases ha : memNat a [x, y, z] <;> cases hb : memNat b [x, y, z]
          · exfalso
            have hdisj : ∀ w, memNat w [a, b] = true → memNat w [x, y, z] = false := by
              intro w hw; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with rfl | rfl <;> assumption
            rw [countBoth_eq_zero_of_disj _ _ hdisj] at hcb; omega
          · right; exact ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · exfalso
            have hsub : ∀ w, memNat w [a, b] = true → memNat w [x, y, z] = true := by
              intro w hw; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with rfl | rfl <;> assumption
            have heq : unionSorted [a, b] [x, y, z] = [x, y, z] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩))
                (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)
              intro w; rw [memNat_unionSorted]
              cases h1 : memNat w [a, b] with
              | false => rfl
              | true => rw [hsub w h1]; rfl
            dsimp only [unionRow3, Row3.toList] at h4; rw [heq] at h4; simp at h4
        have hmk : ∀ u p q : Nat, (u = a ∨ u = b) → p < q →
            (∀ w, memNat w [u, p, q] = memNat w [x, y, z]) → is4AP22U a b p q = true := by
          intro u p q hu hpq hmx
          apply is4AP22U_of_4ap hs_pos (by omega) (by omega)
          intro w; rw [← hU]; unfold unionRow3; rw [memNat_unionSorted]
          change memNat w [a, b, p, q] = (memNat w [a, b] || memNat w [x, y, z])
          rw [← hmx w]
          rcases hu with rfl | rfl
          · simp only [memNat, Bool.or_false]; cases w == u <;> cases w == b <;> cases w == p <;> cases w == q <;> rfl
          · simp only [memNat, Bool.or_false]; cases w == a <;> cases w == u <;> cases w == p <;> cases w == q <;> rfl
        have := ite_bInt_nonneg (x = a) (is4AP22U a b y z = true)
        have := ite_bInt_nonneg (y = a) (is4AP22U a b x z = true)
        have := ite_bInt_nonneg (z = a) (is4AP22U a b x y = true)
        have := ite_bInt_nonneg (x = b) (is4AP22U a b y z = true)
        have := ite_bInt_nonneg (y = b) (is4AP22U a b x z = true)
        have := ite_bInt_nonneg (z = b) (is4AP22U a b x y = true)
        rcases ha_or_b with ⟨ha, _⟩ | ⟨hb, _⟩
        · simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at ha
          rcases ha with h1 | h1 | h1
          · have hk := hmk a y z (Or.inl rfl) hyz (fun w => by rw [h1])
            rw [ite_eq_left h1.symm, bInt_pos hk]; omega
          · have hk := hmk a x z (Or.inl rfl) (by omega) (fun w => by rw [h1]; exact memNat_swap12 x y z w)
            rw [ite_eq_left h1.symm, bInt_pos hk]; omega
          · have hk := hmk a x y (Or.inl rfl) hxy (fun w => by rw [h1]; exact memNat_rot3 x y z w)
            rw [ite_eq_left h1.symm, bInt_pos hk]; omega
        · simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb with h1 | h1 | h1
          · have hk := hmk b y z (Or.inr rfl) hyz (fun w => by rw [h1])
            rw [ite_eq_left h1.symm, bInt_pos hk]; omega
          · have hk := hmk b x z (Or.inr rfl) (by omega) (fun w => by rw [h1]; exact memNat_swap12 x y z w)
            rw [ite_eq_left h1.symm, bInt_pos hk]; omega
          · have hk := hmk b x y (Or.inr rfl) hxy (fun w => by rw [h1]; exact memNat_rot3 x y z w)
            rw [ite_eq_left h1.symm, bInt_pos hk]; omega
      · rw [bInt_neg h4]
        have := ite_bInt_nonneg (x = a) (is4AP22U a b y z = true)
        have := ite_bInt_nonneg (y = a) (is4AP22U a b x z = true)
        have := ite_bInt_nonneg (z = a) (is4AP22U a b x y = true)
        have := ite_bInt_nonneg (x = b) (is4AP22U a b y z = true)
        have := ite_bInt_nonneg (y = b) (is4AP22U a b x z = true)
        have := ite_bInt_nonneg (z = b) (is4AP22U a b x y = true); omega
    have hs := sumTriples_le hcov
    rw [sumTriples_add_fn] at hs
    have fa := sumTriples_fixOne_le (N := N) (u := a) (g := fun p q => bInt (is4AP22U a b p q = true)) (fun _ _ _ _ => bInt_nonneg _)
    have fb := sumTriples_fixOne_le (N := N) (u := b) (g := fun p q => bInt (is4AP22U a b p q = true)) (fun _ _ _ _ => bInt_nonneg _)
    have h6 := sumPairs_is4AP22U_le_6 N a b
    omega
  have h5 := sumTriples_is5AP_from_pair_le_10 (N := N) hab
  omega

theorem rowSum_32_le_800 {N x y z : Nat} (hxy : x < y) (hyz : y < z) :
    sumPairs N (fun a b => absInt (deltaW N (.two a b) (.three x y z))) ≤ 800 := by
  have hpt := sumPairs_le (N := N) (fun a b hab _ => deltaW_two_three_bound (N := N) hab hxy hyz)
  rw [sumPairs_add_fn, sumPairs_mul_left, sumPairs_mul_left] at hpt
  -- Bound sumPairs of is23Ov1 a b x y z by 6 = 3 * 2!
  have hov1 : sumPairs N (fun a b => bInt (is23Ov1 a b x y z = true)) ≤ 6 := by
    have hcov : ∀ a b, a < b → b < N →
        bInt (is23Ov1 a b x y z = true) ≤
        ((if a = x then bInt (is4APTripleWith x y z b = true) else 0) +
         (if b = x then bInt (is4APTripleWith x y z a = true) else 0)) +
        ((if a = y then bInt (is4APTripleWith x y z b = true) else 0) +
         (if b = y then bInt (is4APTripleWith x y z a = true) else 0)) +
        ((if a = z then bInt (is4APTripleWith x y z b = true) else 0) +
         (if b = z then bInt (is4APTripleWith x y z a = true) else 0)) := by
      intro a b hab _
      by_cases h4 : is23Ov1 a b x y z = true
      · rw [bInt_pos h4]
        simp only [is23Ov1, Bool.and_eq_true, beq_iff_eq] at h4
        have hss : StrictlySorted (unionRow3 (.two a b) (.three x y z)) :=
          strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
        obtain ⟨t, s, hs_pos, hU⟩ := (is4APList_len4_iff hss h4.1).mp h4.2
        have hcb : countBoth (fun w => memNat w [a, b]) (fun w => memNat w [x, y, z])
            (unionSorted [a, b] [x, y, z]) = 1 := by
          have hl := length_unionSorted_add_inter [a, b] [x, y, z] ⟨hab, trivial⟩ ⟨hxy, hyz, trivial⟩
          simp only [List.length_cons, List.length_nil] at hl
          dsimp only [unionRow3, Row3.toList] at h4; omega
        have hmk : ∀ u v : Nat, memNat u [x, y, z] = true → memNat v [x, y, z] = false →
            (∀ w, memNat w [u, v] = memNat w [a, b]) → is4APTripleWith x y z v = true := by
          intro u v hu hv hma
          have hne_x : v ≠ x := fun e => by subst e; simp [memNat] at hv
          have hne_y : v ≠ y := fun e => by subst e; simp [memNat] at hv
          have hne_z : v ≠ z := fun e => by subst e; simp [memNat] at hv
          rw [is4APTripleWith_eq_has4AP_union hxy hyz hne_x hne_y hne_z]
          have heq : unionSorted [v] [x, y, z] = [t, t + s, t + 2 * s, t + 3 * s] := by
            apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩))
              (show StrictlySorted [t, t + s, t + 2 * s, t + 3 * s] from ⟨by omega, by omega, by omega, trivial⟩)
            intro w; rw [← hU]; unfold unionRow3; rw [memNat_unionSorted, memNat_unionSorted]
            change (memNat w [v] || memNat w [x, y, z]) = (memNat w [a, b] || memNat w [x, y, z])
            rw [← hma w]
            by_cases hwu : w = u
            · subst hwu; rw [hu]; simp [memNat]
            · simp [memNat, beq_false_of_ne hwu]
          rw [heq]; exact (is4APList_len4_iff (show StrictlySorted [t, t + s, t + 2 * s, t + 3 * s] from ⟨by omega, by omega, by omega, trivial⟩) rfl).mpr ⟨t, s, hs_pos, rfl⟩
        have := ite_bInt_nonneg (a = x) (is4APTripleWith x y z b = true)
        have := ite_bInt_nonneg (b = x) (is4APTripleWith x y z a = true)
        have := ite_bInt_nonneg (a = y) (is4APTripleWith x y z b = true)
        have := ite_bInt_nonneg (b = y) (is4APTripleWith x y z a = true)
        have := ite_bInt_nonneg (a = z) (is4APTripleWith x y z b = true)
        have := ite_bInt_nonneg (b = z) (is4APTripleWith x y z a = true)
        cases ha : memNat a [x, y, z] <;> cases hb : memNat b [x, y, z]
        · exfalso
          have hdisj : ∀ w, memNat w [a, b] = true → memNat w [x, y, z] = false := by
            intro w hw; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw
            rcases hw with rfl | rfl <;> assumption
          rw [countBoth_eq_zero_of_disj _ _ hdisj] at hcb; omega
        · have hk := hmk b a hb ha (fun w => by simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> rfl)
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb with h1 | h1 | h1 <;> (rw [ite_eq_left h1, bInt_pos hk]; omega)
        · have hk := hmk a b ha hb (fun _ => rfl)
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at ha
          rcases ha with h1 | h1 | h1 <;> (rw [ite_eq_left h1, bInt_pos hk]; omega)
        · exfalso
          have hsub : ∀ w, memNat w [a, b] = true → memNat w [x, y, z] = true := by
            intro w hw; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw
            rcases hw with rfl | rfl <;> assumption
          have heq : unionSorted [a, b] [x, y, z] = [x, y, z] := by
            apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩))
              (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)
            intro w; rw [memNat_unionSorted]
            cases h1 : memNat w [a, b] with
            | false => rfl
            | true => rw [hsub w h1]; rfl
          dsimp only [unionRow3, Row3.toList] at h4; rw [heq] at h4; simp at h4
      · rw [bInt_neg h4]
        have := ite_bInt_nonneg (a = x) (is4APTripleWith x y z b = true)
        have := ite_bInt_nonneg (b = x) (is4APTripleWith x y z a = true)
        have := ite_bInt_nonneg (a = y) (is4APTripleWith x y z b = true)
        have := ite_bInt_nonneg (b = y) (is4APTripleWith x y z a = true)
        have := ite_bInt_nonneg (a = z) (is4APTripleWith x y z b = true)
        have := ite_bInt_nonneg (b = z) (is4APTripleWith x y z a = true); omega
    have hs := sumPairs_le hcov
    rw [sumPairs_add_fn, sumPairs_add_fn] at hs
    have fx := sumPairs_fixOne_le (N := N) (u := x) (g := fun w => bInt (is4APTripleWith x y z w = true)) (fun _ _ => bInt_nonneg _)
    have fy := sumPairs_fixOne_le (N := N) (u := y) (g := fun w => bInt (is4APTripleWith x y z w = true)) (fun _ _ => bInt_nonneg _)
    have fz := sumPairs_fixOne_le (N := N) (u := z) (g := fun w => bInt (is4APTripleWith x y z w = true)) (fun _ _ => bInt_nonneg _)
    have h2 := sumRange_is4APTripleWith_le_2 (N := N) hxy hyz
    omega
  have h5 := sumPairs_is5AP_from_triple_le_10 (N := N) hxy hyz
  omega

/-- Row-sum bound for `(3,3)` `ov = 2` (`len = 4`): at most `6 * 1800 = 10800`. -/
theorem rowSum_33_ov2_le_10800 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumTriples N (fun x y z =>
      if (unionRow3 (.three a b c) (.three x y z)).length == 4 then
        absInt (deltaW N (.three a b c) (.three x y z))
      else 0) ≤ 10800 := by
  have hpt : ∀ x y z, x < y → y < z → z < N →
      (if (unionRow3 (.three a b c) (.three x y z)).length == 4 then
        absInt (deltaW N (.three a b c) (.three x y z)) else 0) ≤
      1800 * (((if x = a ∧ y = b then bInt (is4APTripleWith a b c z = true) else 0) +
               (if x = a ∧ z = b then bInt (is4APTripleWith a b c y = true) else 0) +
               (if y = a ∧ z = b then bInt (is4APTripleWith a b c x = true) else 0)) +
              ((if x = a ∧ y = c then bInt (is4APTripleWith a b c z = true) else 0) +
               (if x = a ∧ z = c then bInt (is4APTripleWith a b c y = true) else 0) +
               (if y = a ∧ z = c then bInt (is4APTripleWith a b c x = true) else 0)) +
              ((if x = b ∧ y = c then bInt (is4APTripleWith a b c z = true) else 0) +
               (if x = b ∧ z = c then bInt (is4APTripleWith a b c y = true) else 0) +
               (if y = b ∧ z = c then bInt (is4APTripleWith a b c x = true) else 0))) := by
    intro x y z hxy hyz _
    by_cases hlen4 : (unionRow3 (.three a b c) (.three x y z)).length = 4
    · have hbeq : ((unionRow3 (.three a b c) (.three x y z)).length == 4) = true := beq_iff_eq.mpr hlen4
      rw [ite_eq_left hbeq]
      have hbd := deltaW_three_three_len4_bound (N := N) hab hbc hxy hyz hlen4
      by_cases h4 : is33Ov2 a b c x y z = true
      · rw [bInt_pos h4] at hbd
        simp only [is33Ov2, Bool.and_eq_true, beq_iff_eq] at h4
        have hss : StrictlySorted (unionRow3 (.three a b c) (.three x y z)) :=
          strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
        obtain ⟨t, s, hs_pos, hU⟩ := (is4APList_len4_iff hss h4.1).mp h4.2
        have hcb : countBoth (fun w => memNat w [a, b, c]) (fun w => memNat w [x, y, z])
            (unionSorted [a, b, c] [x, y, z]) = 2 := by
          have hl := length_unionSorted_add_inter [a, b, c] [x, y, z] ⟨hab, hbc, trivial⟩ ⟨hxy, hyz, trivial⟩
          simp only [List.length_cons, List.length_nil] at hl
          dsimp only [unionRow3, Row3.toList] at h4; omega
        have hmk : ∀ p q w : Nat, p < q →
            memNat p [a, b, c] = true → memNat q [a, b, c] = true → memNat w [a, b, c] = false →
            (∀ u, memNat u [p, q, w] = memNat u [x, y, z]) →
            is4APTripleWith a b c w = true := by
          intro p q w _ hp hq hw hmx
          have hna : w ≠ a := fun e => by subst e; simp [memNat] at hw
          have hnb : w ≠ b := fun e => by subst e; simp [memNat] at hw
          have hnc : w ≠ c := fun e => by subst e; simp [memNat] at hw
          rw [is4APTripleWith_eq_has4AP_union hab hbc hna hnb hnc]
          have heq : unionSorted [w] [a, b, c] = [t, t + s, t + 2 * s, t + 3 * s] := by
            apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩))
              (show StrictlySorted [t, t + s, t + 2 * s, t + 3 * s] from ⟨by omega, by omega, by omega, trivial⟩)
            intro u; rw [← hU]; unfold unionRow3; rw [memNat_unionSorted, memNat_unionSorted]
            change (memNat u [w] || memNat u [a, b, c]) = (memNat u [a, b, c] || memNat u [x, y, z])
            rw [← hmx u]
            by_cases hup : u = p
            · subst hup; rw [hp]; simp [memNat]
            · by_cases huq : u = q
              · subst huq; rw [hq]; simp [memNat]
              · simp [memNat, beq_false_of_ne hup, beq_false_of_ne huq, Bool.or_comm]
          rw [heq]; exact (is4APList_len4_iff (show StrictlySorted [t, t + s, t + 2 * s, t + 3 * s] from ⟨by omega, by omega, by omega, trivial⟩) rfl).mpr ⟨t, s, hs_pos, rfl⟩
        have := ite_bInt_nonneg (x = a ∧ y = b) (is4APTripleWith a b c z = true)
        have := ite_bInt_nonneg (x = a ∧ z = b) (is4APTripleWith a b c y = true)
        have := ite_bInt_nonneg (y = a ∧ z = b) (is4APTripleWith a b c x = true)
        have := ite_bInt_nonneg (x = a ∧ y = c) (is4APTripleWith a b c z = true)
        have := ite_bInt_nonneg (x = a ∧ z = c) (is4APTripleWith a b c y = true)
        have := ite_bInt_nonneg (y = a ∧ z = c) (is4APTripleWith a b c x = true)
        have := ite_bInt_nonneg (x = b ∧ y = c) (is4APTripleWith a b c z = true)
        have := ite_bInt_nonneg (x = b ∧ z = c) (is4APTripleWith a b c y = true)
        have := ite_bInt_nonneg (y = b ∧ z = c) (is4APTripleWith a b c x = true)
        have hssU : StrictlySorted (unionSorted [a, b, c] [x, y, z]) :=
          strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)
        cases hx : memNat x [a, b, c] <;> cases hy : memNat y [a, b, c] <;> cases hz : memNat z [a, b, c]
        · exfalso
          have hd : ∀ u, memNat u [a, b, c] = true → memNat u [x, y, z] = false := by
            intro u hu
            by_cases hux : memNat u [x, y, z] = true
            · simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hux
              rcases hux with rfl | rfl | rfl
              · rw [hu] at hx; cases hx
              · rw [hu] at hy; cases hy
              · rw [hu] at hz; cases hz
            · exact Bool.eq_false_iff.mpr hux
          rw [countBoth_eq_zero_of_disj _ _ hd] at hcb; omega
        · exfalso
          have hu : ∀ w, memNat w [a, b, c] = true → memNat w [x, y, z] = true → w = z := by
            intro w hw1 hw2; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw2
            rcases hw2 with rfl | rfl | rfl
            · rw [hw1] at hx; cases hx
            · rw [hw1] at hy; cases hy
            · rfl
          have := countBoth_le_one_of_unique [a, b, c] [x, y, z] z hu hssU; omega
        · exfalso
          have hu : ∀ w, memNat w [a, b, c] = true → memNat w [x, y, z] = true → w = y := by
            intro w hw1 hw2; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw2
            rcases hw2 with rfl | rfl | rfl
            · rw [hw1] at hx; cases hx
            · rfl
            · rw [hw1] at hz; cases hz
          have := countBoth_le_one_of_unique [a, b, c] [x, y, z] y hu hssU; omega
        · -- y, z in [a, b, c], x not in [a, b, c]!
          have hk := hmk y z x hyz hy hz hx (fun w => by simp only [memNat, Bool.or_false]; cases w == x <;> cases w == y <;> cases w == z <;> rfl)
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hy hz
          rcases hy with h1 | h1 | h1 <;> rcases hz with h2 | h2 | h2
          all_goals try omega
          all_goals (have h12 := And.intro h1 h2; rw [ite_eq_left h12, bInt_pos hk]; omega)
        · exfalso
          have hu : ∀ w, memNat w [a, b, c] = true → memNat w [x, y, z] = true → w = x := by
            intro w hw1 hw2; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw2
            rcases hw2 with rfl | rfl | rfl
            · rfl
            · rw [hw1] at hy; cases hy
            · rw [hw1] at hz; cases hz
          have := countBoth_le_one_of_unique [a, b, c] [x, y, z] x hu hssU; omega
        · -- x, z in [a, b, c], y not in [a, b, c]!
          have hk := hmk x z y (by omega) hx hz hy (fun w => by simp only [memNat, Bool.or_false]; cases w == x <;> cases w == y <;> cases w == z <;> rfl)
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx hz
          rcases hx with h1 | h1 | h1 <;> rcases hz with h2 | h2 | h2
          all_goals try omega
          all_goals (have h12 := And.intro h1 h2; rw [ite_eq_left h12, bInt_pos hk]; omega)
        · -- x, y in [a, b, c], z not in [a, b, c]!
          have hk := hmk x y z hxy hx hy hz (fun _ => rfl)
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx hy
          rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
          all_goals try omega
          all_goals (have h12 := And.intro h1 h2; rw [ite_eq_left h12, bInt_pos hk]; omega)
        · exfalso
          have hsub : ∀ u, memNat u [x, y, z] = true → memNat u [a, b, c] = true := by
            intro u hu; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have heq : unionSorted [a, b, c] [x, y, z] = [a, b, c] := by
            apply strictlySorted_ext hssU (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
            intro u; rw [memNat_unionSorted]
            cases h1 : memNat u [x, y, z] with
            | false => simp
            | true => rw [hsub u h1]; simp
          dsimp only [unionRow3, Row3.toList] at hlen4; rw [heq] at hlen4; simp at hlen4
      · rw [bInt_neg h4] at hbd
        have := ite_bInt_nonneg (x = a ∧ y = b) (is4APTripleWith a b c z = true)
        have := ite_bInt_nonneg (x = a ∧ z = b) (is4APTripleWith a b c y = true)
        have := ite_bInt_nonneg (y = a ∧ z = b) (is4APTripleWith a b c x = true)
        have := ite_bInt_nonneg (x = a ∧ y = c) (is4APTripleWith a b c z = true)
        have := ite_bInt_nonneg (x = a ∧ z = c) (is4APTripleWith a b c y = true)
        have := ite_bInt_nonneg (y = a ∧ z = c) (is4APTripleWith a b c x = true)
        have := ite_bInt_nonneg (x = b ∧ y = c) (is4APTripleWith a b c z = true)
        have := ite_bInt_nonneg (x = b ∧ z = c) (is4APTripleWith a b c y = true)
        have := ite_bInt_nonneg (y = b ∧ z = c) (is4APTripleWith a b c x = true)
        omega
    · have hbeq : ((unionRow3 (.three a b c) (.three x y z)).length == 4) = false := beq_false_of_ne hlen4
      rw [ite_eq_right (by simp [hbeq])]
      have := ite_bInt_nonneg (x = a ∧ y = b) (is4APTripleWith a b c z = true)
      have := ite_bInt_nonneg (x = a ∧ z = b) (is4APTripleWith a b c y = true)
      have := ite_bInt_nonneg (y = a ∧ z = b) (is4APTripleWith a b c x = true)
      have := ite_bInt_nonneg (x = a ∧ y = c) (is4APTripleWith a b c z = true)
      have := ite_bInt_nonneg (x = a ∧ z = c) (is4APTripleWith a b c y = true)
      have := ite_bInt_nonneg (y = a ∧ z = c) (is4APTripleWith a b c x = true)
      have := ite_bInt_nonneg (x = b ∧ y = c) (is4APTripleWith a b c z = true)
      have := ite_bInt_nonneg (x = b ∧ z = c) (is4APTripleWith a b c y = true)
      have := ite_bInt_nonneg (y = b ∧ z = c) (is4APTripleWith a b c x = true)
      omega
  have hs := sumTriples_le hpt
  rw [sumTriples_mul_left, sumTriples_add_fn, sumTriples_add_fn] at hs
  have fab := sumTriples_fixTwo_le (N := N) hab (g := fun w => bInt (is4APTripleWith a b c w = true)) (fun _ _ => bInt_nonneg _)
  have fac := sumTriples_fixTwo_le (N := N) (Nat.lt_trans hab hbc) (g := fun w => bInt (is4APTripleWith a b c w = true)) (fun _ _ => bInt_nonneg _)
  have fbc := sumTriples_fixTwo_le (N := N) hbc (g := fun w => bInt (is4APTripleWith a b c w = true)) (fun _ _ => bInt_nonneg _)
  have h2 := sumRange_is4APTripleWith_le_2 (N := N) hab hbc
  omega

/-- Row-sum bound for `(3,3)` `ov = 1` (`len = 5`): at most `128 * (18 + 30) = 6144`. -/
theorem rowSum_33_ov1_le_6144 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumTriples N (fun x y z =>
      if (unionRow3 (.three a b c) (.three x y z)).length == 5 then
        absInt (deltaW N (.three a b c) (.three x y z))
      else 0) ≤ 6144 := by
  have hpt : ∀ x y z, x < y → y < z → z < N →
      (if (unionRow3 (.three a b c) (.three x y z)).length == 5 then
        absInt (deltaW N (.three a b c) (.three x y z)) else 0) ≤
      128 * ((((if x = a then bInt (is4AP22U b c y z = true) else 0) +
               (if y = a then bInt (is4AP22U b c x z = true) else 0) +
               (if z = a then bInt (is4AP22U b c x y = true) else 0)) +
              ((if x = b then bInt (is4AP22U a c y z = true) else 0) +
               (if y = b then bInt (is4AP22U a c x z = true) else 0) +
               (if z = b then bInt (is4AP22U a c x y = true) else 0)) +
              ((if x = c then bInt (is4AP22U a b y z = true) else 0) +
               (if y = c then bInt (is4AP22U a b x z = true) else 0) +
               (if z = c then bInt (is4AP22U a b x y = true) else 0))) +
             (((if x = a then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
               (if y = a then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
               (if z = a then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)) +
              ((if x = b then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
               (if y = b then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
               (if z = b then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)) +
              ((if x = c then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
               (if y = c then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
               (if z = c then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)))) := by
    intro x y z hxy hyz _
    by_cases hlen5 : (unionRow3 (.three a b c) (.three x y z)).length = 5
    · rw [ite_eq_left (beq_iff_eq.mpr hlen5)]
      have hbd := deltaW_three_three_len5_bound (N := N) hab hbc hxy hyz hlen5
      -- Term 1: bInt (is33Ov1Drop a b c x y z) ≤ the 9-term sum
      have hd1 : bInt (is33Ov1Drop a b c x y z) ≤
          ((if x = a then bInt (is4AP22U b c y z = true) else 0) +
           (if y = a then bInt (is4AP22U b c x z = true) else 0) +
           (if z = a then bInt (is4AP22U b c x y = true) else 0)) +
          ((if x = b then bInt (is4AP22U a c y z = true) else 0) +
           (if y = b then bInt (is4AP22U a c x z = true) else 0) +
           (if z = b then bInt (is4AP22U a c x y = true) else 0)) +
          ((if x = c then bInt (is4AP22U a b y z = true) else 0) +
           (if y = c then bInt (is4AP22U a b x z = true) else 0) +
           (if z = c then bInt (is4AP22U a b x y = true) else 0)) := by
        have := ite_bInt_nonneg (x = a) (is4AP22U b c y z = true)
        have := ite_bInt_nonneg (y = a) (is4AP22U b c x z = true)
        have := ite_bInt_nonneg (z = a) (is4AP22U b c x y = true)
        have := ite_bInt_nonneg (x = b) (is4AP22U a c y z = true)
        have := ite_bInt_nonneg (y = b) (is4AP22U a c x z = true)
        have := ite_bInt_nonneg (z = b) (is4AP22U a c x y = true)
        have := ite_bInt_nonneg (x = c) (is4AP22U a b y z = true)
        have := ite_bInt_nonneg (y = c) (is4AP22U a b x z = true)
        have := ite_bInt_nonneg (z = c) (is4AP22U a b x y = true)
        by_cases hdr : is33Ov1Drop a b c x y z
        · rw [bInt_pos hdr]
          rcases hdr.2 with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;>
          (rw [ite_eq_left e.symm, bInt_pos h]; omega)
        · rw [bInt_neg hdr]; omega
      -- Term 2: bInt (is5APList (unionRow3 I J)) ≤ the 9-term sum (since length = 5 -> I ∩ J nonempty!)
      have hd2 : bInt (is5APList (unionRow3 (.three a b c) (.three x y z)) = true) ≤
          ((if x = a then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
           (if y = a then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
           (if z = a then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)) +
          ((if x = b then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
           (if y = b then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
           (if z = b then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)) +
          ((if x = c then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
           (if y = c then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
           (if z = c then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)) := by
        have := ite_bInt_nonneg (x = a) (is5APList (unionRow3 (.two y z) (.three a b c)) = true)
        have := ite_bInt_nonneg (y = a) (is5APList (unionRow3 (.two x z) (.three a b c)) = true)
        have := ite_bInt_nonneg (z = a) (is5APList (unionRow3 (.two x y) (.three a b c)) = true)
        have := ite_bInt_nonneg (x = b) (is5APList (unionRow3 (.two y z) (.three a b c)) = true)
        have := ite_bInt_nonneg (y = b) (is5APList (unionRow3 (.two x z) (.three a b c)) = true)
        have := ite_bInt_nonneg (z = b) (is5APList (unionRow3 (.two x y) (.three a b c)) = true)
        have := ite_bInt_nonneg (x = c) (is5APList (unionRow3 (.two y z) (.three a b c)) = true)
        have := ite_bInt_nonneg (y = c) (is5APList (unionRow3 (.two x z) (.three a b c)) = true)
        have := ite_bInt_nonneg (z = c) (is5APList (unionRow3 (.two x y) (.three a b c)) = true)
        by_cases h5 : is5APList (unionRow3 (.three a b c) (.three x y z)) = true
        · rw [bInt_pos h5]
          have hcb : countBoth (fun w => memNat w [a, b, c]) (fun w => memNat w [x, y, z])
              (unionSorted [a, b, c] [x, y, z]) = 1 := by
            have hl := length_unionSorted_add_inter [a, b, c] [x, y, z] ⟨hab, hbc, trivial⟩ ⟨hxy, hyz, trivial⟩
            simp only [List.length_cons, List.length_nil] at hl
            dsimp only [unionRow3, Row3.toList] at hlen5; omega
          have hov : memNat x [a, b, c] = true ∨ memNat y [a, b, c] = true ∨ memNat z [a, b, c] = true := by
            cases hx : memNat x [a, b, c] <;> cases hy : memNat y [a, b, c] <;> cases hz : memNat z [a, b, c]
            · exfalso
              have hdisj : ∀ w, memNat w [a, b, c] = true → memNat w [x, y, z] = false := by
                intro w hw
                by_cases hwx : memNat w [x, y, z] = true
                · simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hwx
                  rcases hwx with rfl | rfl | rfl
                  · rw [hw] at hx; cases hx
                  · rw [hw] at hy; cases hy
                  · rw [hw] at hz; cases hz
                · exact Bool.eq_false_iff.mpr hwx
              rw [countBoth_eq_zero_of_disj _ _ hdisj] at hcb; omega
            all_goals simp
          have hred : ∀ u p q : Nat, memNat u [a, b, c] = true →
              (∀ w, memNat w [u, p, q] = memNat w [x, y, z]) →
              unionRow3 (.two p q) (.three a b c) = unionRow3 (.three a b c) (.three x y z) := by
            intro u p q hu hmx
            apply strictlySorted_ext
              (strictlySorted_unionSorted (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩))
              (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩))
            intro w; rw [memNat_unionSorted, memNat_unionSorted]
            change (memNat w [p, q] || memNat w [a, b, c]) = (memNat w [a, b, c] || memNat w [x, y, z])
            rw [← hmx w]
            by_cases hwu : w = u
            · subst hwu; rw [hu]; simp [memNat]
            · simp [memNat, beq_false_of_ne hwu, Bool.or_comm]
          rcases hov with hx | hy | hz
          · have heq := hred x y z hx (fun _ => rfl)
            rw [← heq] at h5
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx
            rcases hx with h1 | h1 | h1 <;> (rw [ite_eq_left h1, bInt_pos h5]; omega)
          · have heq := hred y x z hy (memNat_swap12 x y z)
            rw [← heq] at h5
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hy
            rcases hy with h1 | h1 | h1 <;> (rw [ite_eq_left h1, bInt_pos h5]; omega)
          · have heq := hred z x y hz (memNat_rot3 x y z)
            rw [← heq] at h5
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz
            rcases hz with h1 | h1 | h1 <;> (rw [ite_eq_left h1, bInt_pos h5]; omega)
        · rw [bInt_neg h5]; omega
      omega
    · rw [ite_eq_right (by simp [beq_false_of_ne hlen5])]
      have := ite_bInt_nonneg (x = a) (is4AP22U b c y z = true)
      have := ite_bInt_nonneg (y = a) (is4AP22U b c x z = true)
      have := ite_bInt_nonneg (z = a) (is4AP22U b c x y = true)
      have := ite_bInt_nonneg (x = b) (is4AP22U a c y z = true)
      have := ite_bInt_nonneg (y = b) (is4AP22U a c x z = true)
      have := ite_bInt_nonneg (z = b) (is4AP22U a c x y = true)
      have := ite_bInt_nonneg (x = c) (is4AP22U a b y z = true)
      have := ite_bInt_nonneg (y = c) (is4AP22U a b x z = true)
      have := ite_bInt_nonneg (z = c) (is4AP22U a b x y = true)
      have := ite_bInt_nonneg (x = a) (is5APList (unionRow3 (.two y z) (.three a b c)) = true)
      have := ite_bInt_nonneg (y = a) (is5APList (unionRow3 (.two x z) (.three a b c)) = true)
      have := ite_bInt_nonneg (z = a) (is5APList (unionRow3 (.two x y) (.three a b c)) = true)
      have := ite_bInt_nonneg (x = b) (is5APList (unionRow3 (.two y z) (.three a b c)) = true)
      have := ite_bInt_nonneg (y = b) (is5APList (unionRow3 (.two x z) (.three a b c)) = true)
      have := ite_bInt_nonneg (z = b) (is5APList (unionRow3 (.two x y) (.three a b c)) = true)
      have := ite_bInt_nonneg (x = c) (is5APList (unionRow3 (.two y z) (.three a b c)) = true)
      have := ite_bInt_nonneg (y = c) (is5APList (unionRow3 (.two x z) (.three a b c)) = true)
      have := ite_bInt_nonneg (z = c) (is5APList (unionRow3 (.two x y) (.three a b c)) = true); omega
  have hs := sumTriples_le hpt
  let F1 (x y z : Nat) : Int := (if x = a then bInt (is4AP22U b c y z = true) else 0) +
    (if y = a then bInt (is4AP22U b c x z = true) else 0) + (if z = a then bInt (is4AP22U b c x y = true) else 0)
  let F2 (x y z : Nat) : Int := (if x = b then bInt (is4AP22U a c y z = true) else 0) +
    (if y = b then bInt (is4AP22U a c x z = true) else 0) + (if z = b then bInt (is4AP22U a c x y = true) else 0)
  let F3 (x y z : Nat) : Int := (if x = c then bInt (is4AP22U a b y z = true) else 0) +
    (if y = c then bInt (is4AP22U a b x z = true) else 0) + (if z = c then bInt (is4AP22U a b x y = true) else 0)
  let G1 (x y z : Nat) : Int := (if x = a then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
    (if y = a then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
    (if z = a then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)
  let G2 (x y z : Nat) : Int := (if x = b then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
    (if y = b then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
    (if z = b then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)
  let G3 (x y z : Nat) : Int := (if x = c then bInt (is5APList (unionRow3 (.two y z) (.three a b c)) = true) else 0) +
    (if y = c then bInt (is5APList (unionRow3 (.two x z) (.three a b c)) = true) else 0) +
    (if z = c then bInt (is5APList (unionRow3 (.two x y) (.three a b c)) = true) else 0)
  have hsplit : sumTriples N (fun x y z => 128 * ((F1 x y z + F2 x y z + F3 x y z) + (G1 x y z + G2 x y z + G3 x y z))) =
      128 * ((sumTriples N F1 + sumTriples N F2 + sumTriples N F3) +
             (sumTriples N G1 + sumTriples N G2 + sumTriples N G3)) := by
    rw [sumTriples_mul_left,
        sumTriples_add_fn N (fun x y z => F1 x y z + F2 x y z + F3 x y z) (fun x y z => G1 x y z + G2 x y z + G3 x y z),
        sumTriples_add_fn N (fun x y z => F1 x y z + F2 x y z) F3,
        sumTriples_add_fn N F1 F2,
        sumTriples_add_fn N (fun x y z => G1 x y z + G2 x y z) G3,
        sumTriples_add_fn N G1 G2]
  change _ ≤ sumTriples N (fun x y z => 128 * ((F1 x y z + F2 x y z + F3 x y z) + (G1 x y z + G2 x y z + G3 x y z))) at hs
  rw [hsplit] at hs
  have f1 : sumTriples N F1 ≤ sumPairs N (fun p q => bInt (is4AP22U b c p q = true)) :=
    sumTriples_fixOne_le (N := N) (u := a) (g := fun p q => bInt (is4AP22U b c p q = true)) (fun _ _ _ _ => bInt_nonneg _)
  have f2 : sumTriples N F2 ≤ sumPairs N (fun p q => bInt (is4AP22U a c p q = true)) :=
    sumTriples_fixOne_le (N := N) (u := b) (g := fun p q => bInt (is4AP22U a c p q = true)) (fun _ _ _ _ => bInt_nonneg _)
  have f3 : sumTriples N F3 ≤ sumPairs N (fun p q => bInt (is4AP22U a b p q = true)) :=
    sumTriples_fixOne_le (N := N) (u := c) (g := fun p q => bInt (is4AP22U a b p q = true)) (fun _ _ _ _ => bInt_nonneg _)
  have g1 : sumTriples N G1 ≤ sumPairs N (fun p q => bInt (is5APList (unionRow3 (.two p q) (.three a b c)) = true)) :=
    sumTriples_fixOne_le (N := N) (u := a) (g := fun p q => bInt (is5APList (unionRow3 (.two p q) (.three a b c)) = true)) (fun _ _ _ _ => bInt_nonneg _)
  have g2 : sumTriples N G2 ≤ sumPairs N (fun p q => bInt (is5APList (unionRow3 (.two p q) (.three a b c)) = true)) :=
    sumTriples_fixOne_le (N := N) (u := b) (g := fun p q => bInt (is5APList (unionRow3 (.two p q) (.three a b c)) = true)) (fun _ _ _ _ => bInt_nonneg _)
  have g3 : sumTriples N G3 ≤ sumPairs N (fun p q => bInt (is5APList (unionRow3 (.two p q) (.three a b c)) = true)) :=
    sumTriples_fixOne_le (N := N) (u := c) (g := fun p q => bInt (is5APList (unionRow3 (.two p q) (.three a b c)) = true)) (fun _ _ _ _ => bInt_nonneg _)
  have p1 := sumPairs_is4AP22U_le_6 N b c
  have p2 := sumPairs_is4AP22U_le_6 N a c
  have p3 := sumPairs_is4AP22U_le_6 N a b
  have q5 := sumPairs_is5AP_from_triple_le_10 (N := N) hab hbc
  omega

/-- Row-sum bound for `(3,3)` `ov = 0` with `has4APList = true`: at most `16 * (72 + 216) = 4608`. -/
theorem rowSum_33_ov0_4ap_le_4608 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumTriples N (fun x y z =>
      if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
         has4APList (unionRow3 (.three a b c) (.three x y z)) then
        absInt (deltaW N (.three a b c) (.three x y z))
      else 0) ≤ 4608 := by
  -- Subcase 1 indicator (|F1 ∩ I| = 3): J = {w, p, q} with is4APTripleWith a b c w and is4AP22U on one of 6 pairs of {a,b,c,w}
  let sub1 (w p q : Nat) : Int :=
    bInt (is4APTripleWith a b c w = true) *
    (bInt (is4AP22U a b p q = true) + bInt (is4AP22U a c p q = true) + bInt (is4AP22U b c p q = true) +
     bInt (is4AP22U a w p q = true) + bInt (is4AP22U b w p q = true) + bInt (is4AP22U c w p q = true))
  -- Subcase 2 indicator (|F1 ∩ I| = 2): J = {r, p, q} with F1 = {i1,i2,p,q}, u = I \ {i1,i2}, F2 = {u, v1, v2, r}
  let sub2pair (i1 i2 u r p q : Nat) : Int :=
    bInt (is4AP22U i1 i2 p q = true) *
    (bInt (is4AP3U u i1 i2 r = true) + bInt (is4AP3U u i1 p r = true) + bInt (is4AP3U u i1 q r = true) +
     bInt (is4AP3U u i2 p r = true) + bInt (is4AP3U u i2 q r = true) + bInt (is4AP3U u p q r = true))
  let sub2 (r p q : Nat) : Int :=
    sub2pair a b c r p q + sub2pair a c b r p q + sub2pair b c a r p q
  have hsub1_nn : ∀ w p q, 0 ≤ sub1 w p q := by
    intro w p q; dsimp only [sub1]
    exact Int.mul_nonneg (bInt_nonneg _) (by
      have := bInt_nonneg (is4AP22U a b p q = true); have := bInt_nonneg (is4AP22U a c p q = true)
      have := bInt_nonneg (is4AP22U b c p q = true); have := bInt_nonneg (is4AP22U a w p q = true)
      have := bInt_nonneg (is4AP22U b w p q = true); have := bInt_nonneg (is4AP22U c w p q = true); omega)
  have hsub2p_nn : ∀ i1 i2 u r p q, 0 ≤ sub2pair i1 i2 u r p q := by
    intro i1 i2 u r p q; dsimp only [sub2pair]
    exact Int.mul_nonneg (bInt_nonneg _) (by
      have := bInt_nonneg (is4AP3U u i1 i2 r = true); have := bInt_nonneg (is4AP3U u i1 p r = true)
      have := bInt_nonneg (is4AP3U u i1 q r = true); have := bInt_nonneg (is4AP3U u i2 p r = true)
      have := bInt_nonneg (is4AP3U u i2 q r = true); have := bInt_nonneg (is4AP3U u p q r = true); omega)
  have hsub2_nn : ∀ r p q, 0 ≤ sub2 r p q := by
    intro r p q; dsimp only [sub2]
    have := hsub2p_nn a b c r p q; have := hsub2p_nn a c b r p q; have := hsub2p_nn b c a r p q; omega
  -- Helper: from hasTwo4APCover (unionRow3 I J) with disjoint I, J, at least one of sub1 or sub2 is ≥ 1!
  have hcover_hit : ∀ x y z, x < y → y < z →
      (unionRow3 (.three a b c) (.three x y z)).length = 6 →
      hasTwo4APCover (unionRow3 (.three a b c) (.three x y z)) →
      1 ≤ (sub1 x y z + sub1 y x z + sub1 z x y) + (sub2 x y z + sub2 y x z + sub2 z x y) := by
    intro x y z hxy hyz hlen6 hcov
    have hdisj := disjoint_of_length_unionSorted
      (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
      (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩) hlen6
    have hne : ∀ u, memNat u [a, b, c] = true → ∀ v, memNat v [x, y, z] = true → u ≠ v := by
      intro u hu v hv e; subst e; have := hdisj u hu; rw [this] at hv; cases hv
    -- Swap (F1, F2) if needed so F1 contains ≥ 2 elements of {a, b, c}!
    obtain ⟨t1, d1, t2, d2, hd1, hd2, hs1, hs2, hcovU⟩ := hcov
    have hUmem : ∀ w, memNat w (unionRow3 (.three a b c) (.three x y z)) = (memNat w [a, b, c] || memNat w [x, y, z]) := by
      intro w; unfold unionRow3; rw [memNat_unionSorted]; rfl
    have hswap : ∃ (p1 s1 p2 s2 : Nat), 0 < s1 ∧ 0 < s2 ∧
        (∀ w, memNat w [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true → memNat w [a, b, c] = true ∨ memNat w [x, y, z] = true) ∧
        (∀ w, memNat w [p2, p2 + s2, p2 + 2 * s2, p2 + 3 * s2] = true → memNat w [a, b, c] = true ∨ memNat w [x, y, z] = true) ∧
        (∀ w, memNat w [a, b, c] = true ∨ memNat w [x, y, z] = true →
          memNat w [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true ∨ memNat w [p2, p2 + s2, p2 + 2 * s2, p2 + 3 * s2] = true) ∧
        ((memNat a [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true ∧ memNat b [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true) ∨
         (memNat a [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true ∧ memNat c [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true) ∨
         (memNat b [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true ∧ memNat c [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1] = true)) := by
      have ha12 := hcovU a (by rw [hUmem]; simp [memNat])
      have hb12 := hcovU b (by rw [hUmem]; simp [memNat])
      have hc12 := hcovU c (by rw [hUmem]; simp [memNat])
      have s1' : ∀ w, memNat w [t1, t1 + d1, t1 + 2 * d1, t1 + 3 * d1] = true → memNat w [a, b, c] = true ∨ memNat w [x, y, z] = true :=
        fun w hw => Bool.or_eq_true _ _ |>.mp (by rw [← hUmem]; exact hs1 w hw)
      have s2' : ∀ w, memNat w [t2, t2 + d2, t2 + 2 * d2, t2 + 3 * d2] = true → memNat w [a, b, c] = true ∨ memNat w [x, y, z] = true :=
        fun w hw => Bool.or_eq_true _ _ |>.mp (by rw [← hUmem]; exact hs2 w hw)
      have cv' : ∀ w, memNat w [a, b, c] = true ∨ memNat w [x, y, z] = true →
          memNat w [t1, t1 + d1, t1 + 2 * d1, t1 + 3 * d1] = true ∨ memNat w [t2, t2 + d2, t2 + 2 * d2, t2 + 3 * d2] = true :=
        fun w hw => hcovU w (by rw [hUmem, Bool.or_eq_true]; exact hw)
      rcases ha12 with ha1 | ha2 <;> rcases hb12 with hb1 | hb2 <;> rcases hc12 with hc1 | hc2
      · exact ⟨t1, d1, t2, d2, hd1, hd2, s1', s2', cv', Or.inl ⟨ha1, hb1⟩⟩
      · exact ⟨t1, d1, t2, d2, hd1, hd2, s1', s2', cv', Or.inl ⟨ha1, hb1⟩⟩
      · exact ⟨t1, d1, t2, d2, hd1, hd2, s1', s2', cv', Or.inr (Or.inl ⟨ha1, hc1⟩)⟩
      · exact ⟨t2, d2, t1, d1, hd2, hd1, s2', s1', fun w hw => (cv' w hw).symm, Or.inr (Or.inr ⟨hb2, hc2⟩)⟩
      · exact ⟨t1, d1, t2, d2, hd1, hd2, s1', s2', cv', Or.inr (Or.inr ⟨hb1, hc1⟩)⟩
      · exact ⟨t2, d2, t1, d1, hd2, hd1, s2', s1', fun w hw => (cv' w hw).symm, Or.inr (Or.inl ⟨ha2, hc2⟩)⟩
      · exact ⟨t2, d2, t1, d1, hd2, hd1, s2', s1', fun w hw => (cv' w hw).symm, Or.inl ⟨ha2, hb2⟩⟩
      · exact ⟨t2, d2, t1, d1, hd2, hd1, s2', s1', fun w hw => (cv' w hw).symm, Or.inl ⟨ha2, hb2⟩⟩
    obtain ⟨p1, s1, p2, s2, hs1_pos, hs2_pos, hf1U, hf2U, hcov12, hge2⟩ := hswap
    let F1 := [p1, p1 + s1, p1 + 2 * s1, p1 + 3 * s1]
    let F2 := [p2, p2 + s2, p2 + 2 * s2, p2 + 3 * s2]
    have h4eq : ∀ (p s v0 v1 v2 v3 : Nat), 0 < s →
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        memNat v0 [p, p + s, p + 2 * s, p + 3 * s] = true →
        memNat v1 [p, p + s, p + 2 * s, p + 3 * s] = true →
        memNat v2 [p, p + s, p + 2 * s, p + 3 * s] = true →
        memNat v3 [p, p + s, p + 2 * s, p + 3 * s] = true →
        ∀ w, memNat w [v0, v1, v2, v3] = memNat w [p, p + s, p + 2 * s, p + 3 * s] :=
      fun p s v0 v1 v2 v3 _ n01 n02 n03 n12 n13 n23 m0 m1 m2 m3 =>
        mem4_eq_of_distinct p s v0 v1 v2 v3 n01 n02 n03 n12 n13 n23 m0 m1 m2 m3
    have hsubF1 : ∀ w, memNat w F1 = true → w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
      intro w hw; have := hf1U w hw; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at this; omega
    have hsubF2 : ∀ w, memNat w F2 = true → w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
      intro w hw; have := hf2U w hw; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at this; omega
    have hcnt1 : (if memNat a F1 then 1 else 0) + (if memNat b F1 then 1 else 0) + (if memNat c F1 then 1 else 0) +
        (if memNat x F1 then 1 else 0) + (if memNat y F1 then 1 else 0) + (if memNat z F1 then 1 else 0) ≥ 4 :=
      count6_4ap_ge_4 p1 s1 a b c x y z hs1_pos hsubF1
    have hcnt2 : (if memNat a F2 then 1 else 0) + (if memNat b F2 then 1 else 0) + (if memNat c F2 then 1 else 0) +
        (if memNat x F2 then 1 else 0) + (if memNat y F2 then 1 else 0) + (if memNat z F2 then 1 else 0) ≥ 4 :=
      count6_4ap_ge_4 p2 s2 a b c x y z hs2_pos hsubF2
    have hnn1 := hsub1_nn x y z; have hnn2 := hsub1_nn y x z; have hnn3 := hsub1_nn z x y
    have hnn4 := hsub2_nn x y z; have hnn5 := hsub2_nn y x z; have hnn6 := hsub2_nn z x y
    -- Split on whether all 3 of {a, b, c} lie in F1!
    by_cases hallI : memNat a F1 = true ∧ memNat b F1 = true ∧ memNat c F1 = true
    · -- SUBCASE 1: a, b, c ∈ F1! Then 1 of {x, y, z} is in F1, say w, and the other 2 are in F2!
      obtain ⟨ha1, hb1, hc1⟩ := hallI
      -- Helper for a chosen w ∈ {x, y, z} in F1 and the other two p, q ∈ {x, y, z} not in F1!
      have hdo1 : ∀ w p q : Nat,
          memNat w [x, y, z] = true → memNat p [x, y, z] = true → memNat q [x, y, z] = true →
          w ≠ p → w ≠ q → p ≠ q → memNat w F1 = true →
          1 ≤ sub1 w p q := by
        intro w p q hwx hpx hqx hwp hwq hpq hw1
        have hwa : w ≠ a := (hne a (by simp [memNat]) w hwx).symm
        have hwb : w ≠ b := (hne b (by simp [memNat]) w hwx).symm
        have hwc : w ≠ c := (hne c (by simp [memNat]) w hwx).symm
        have hF1_eq := h4eq p1 s1 a b c w hs1_pos (by omega) (by omega) hwa.symm (by omega) hwb.symm hwc.symm ha1 hb1 hc1 hw1
        have h4abcw : is4APTripleWith a b c w = true := by
          have h3u := is4AP3U_of_4ap hs1_pos (by omega) (by omega) (by omega) hwa hwb hwc hF1_eq
          unfold is4AP3U at h3u; rw [sort3_of_sorted hab hbc] at h3u
          simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h3u; exact h3u.2
        -- Since p, q ∉ F1 (as F1 = {a, b, c, w}), p and q MUST be in F2!
        have hp_n1 : memNat p F1 = false := by
          rw [← hF1_eq]; simp only [memNat, Bool.or_false,
            beq_false_of_ne (hne a (by simp [memNat]) p hpx).symm,
            beq_false_of_ne (hne b (by simp [memNat]) p hpx).symm,
            beq_false_of_ne (hne c (by simp [memNat]) p hpx).symm,
            beq_false_of_ne hwp.symm]
        have hq_n1 : memNat q F1 = false := by
          rw [← hF1_eq]; simp only [memNat, Bool.or_false,
            beq_false_of_ne (hne a (by simp [memNat]) q hqx).symm,
            beq_false_of_ne (hne b (by simp [memNat]) q hqx).symm,
            beq_false_of_ne (hne c (by simp [memNat]) q hqx).symm,
            beq_false_of_ne hwq.symm]
        have hp2 : memNat p F2 = true := by
          rcases hcov12 p (Or.inr hpx) with h | h
          · rw [hp_n1] at h; cases h
          · exact h
        have hq2 : memNat q F2 = true := by
          rcases hcov12 q (Or.inr hqx) with h | h
          · rw [hq_n1] at h; cases h
          · exact h
        -- At least 2 of {a, b, c, w} are in F2 (since hcnt2 ≥ 4)!
        have hcnt2' : (if memNat a F2 then 1 else 0) + (if memNat b F2 then 1 else 0) +
            (if memNat c F2 then 1 else 0) + (if memNat w F2 then 1 else 0) ≥ 2 := by
          have : (if memNat x F2 then 1 else 0) + (if memNat y F2 then 1 else 0) + (if memNat z F2 then 1 else 0) =
              (if memNat w F2 then 1 else 0) + (if memNat p F2 then 1 else 0) + (if memNat q F2 then 1 else 0) := by
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hwx hpx hqx
            rcases hwx with rfl | rfl | rfl <;> rcases hpx with rfl | rfl | rfl <;> rcases hqx with rfl | rfl | rfl <;> omega
          simp only [hp2, hq2, ite_true] at this
          omega
        have hpair22 : ∀ u1 u2 : Nat, u1 ≠ u2 →
            memNat u1 [a, b, c, w] = true → memNat u2 [a, b, c, w] = true →
            memNat u1 F2 = true → memNat u2 F2 = true → is4AP22U u1 u2 p q = true := by
          intro u1 u2 hu12 mu1 mu2 fu1 fu2
          have hu1p : u1 ≠ p := fun e => by subst e; rw [hF1_eq, hp_n1] at mu1; cases mu1
          have hu1q : u1 ≠ q := fun e => by subst e; rw [hF1_eq, hq_n1] at mu1; cases mu1
          have hu2p : u2 ≠ p := fun e => by subst e; rw [hF1_eq, hp_n1] at mu2; cases mu2
          have hu2q : u2 ≠ q := fun e => by subst e; rw [hF1_eq, hq_n1] at mu2; cases mu2
          exact is4AP22U_of_4ap hs2_pos hu12 hpq (h4eq p2 s2 u1 u2 p q hs2_pos hu12 hu1p hu1q hu2p hu2q hpq fu1 fu2 hp2 hq2)
        dsimp only [sub1]
        rw [bInt_pos h4abcw, Int.one_mul]
        have := bInt_nonneg (is4AP22U a b p q = true); have := bInt_nonneg (is4AP22U a c p q = true)
        have := bInt_nonneg (is4AP22U b c p q = true); have := bInt_nonneg (is4AP22U a w p q = true)
        have := bInt_nonneg (is4AP22U b w p q = true); have := bInt_nonneg (is4AP22U c w p q = true)
        cases fa2 : memNat a F2 <;> cases fb2 : memNat b F2 <;> cases fc2 : memNat c F2 <;> cases fw2 : memNat w F2
        all_goals simp [fa2, fb2, fc2, fw2] at hcnt2'
        all_goals first
          | (rw [bInt_pos (hpair22 a b (by omega) (by simp [memNat]) (by simp [memNat]) fa2 fb2)]; omega)
          | (rw [bInt_pos (hpair22 a c (by omega) (by simp [memNat]) (by simp [memNat]) fa2 fc2)]; omega)
          | (rw [bInt_pos (hpair22 b c (by omega) (by simp [memNat]) (by simp [memNat]) fb2 fc2)]; omega)
          | (rw [bInt_pos (hpair22 a w hwa.symm (by simp [memNat]) (by simp [memNat]) fa2 fw2)]; omega)
          | (rw [bInt_pos (hpair22 b w hwb.symm (by simp [memNat]) (by simp [memNat]) fb2 fw2)]; omega)
          | (rw [bInt_pos (hpair22 c w hwc.symm (by simp [memNat]) (by simp [memNat]) fc2 fw2)]; omega)
      cases fx1 : memNat x F1
      · cases fy1 : memNat y F1
        · cases fz1 : memNat z F1
          · simp [ha1, hb1, hc1, fx1, fy1, fz1] at hcnt1
          · have := hdo1 z x y (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fz1; omega
        · have := hdo1 y x z (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fy1; omega
      · have := hdo1 x y z (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fx1; omega
    · -- SUBCASE 2: Exactly 2 of {a, b, c} lie in F1, say {i1, i2}, and u = I \ {i1, i2} is NOT in F1!
      -- Then 2 of {x, y, z}, say {p, q}, lie in F1, and the 3rd, r, is NOT in F1 -> BOTH u and r lie in F2!
      have hdo2 : ∀ i1 i2 u : Nat,
          i1 < i2 → memNat i1 [a, b, c] = true → memNat i2 [a, b, c] = true → memNat u [a, b, c] = true →
          u ≠ i1 → u ≠ i2 →
          memNat i1 F1 = true → memNat i2 F1 = true → memNat u F1 = false →
          1 ≤ sub2pair i1 i2 u x y z + sub2pair i1 i2 u y x z + sub2pair i1 i2 u z x y := by
        intro i1 i2 u hi12 mi1 mi2 mu nui1 nui2 fi1 fi2 fu_n1
        -- Since u ∉ F1 and hcnt1 ≥ 4, at least 2 of {x, y, z} lie in F1!
        have hcntJ1 : (if memNat x F1 then 1 else 0) + (if memNat y F1 then 1 else 0) + (if memNat z F1 then 1 else 0) ≥ 2 := by
          have : (if memNat a F1 then 1 else 0) + (if memNat b F1 then 1 else 0) + (if memNat c F1 then 1 else 0) =
              (if memNat i1 F1 then 1 else 0) + (if memNat i2 F1 then 1 else 0) + (if memNat u F1 then 1 else 0) := by
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at mi1 mi2 mu
            rcases mi1 with rfl | rfl | rfl <;> rcases mi2 with rfl | rfl | rfl <;> rcases mu with rfl | rfl | rfl <;> omega
          simp only [fi1, fi2, fu_n1, Bool.false_eq_true, ite_true, ite_false] at this
          omega
        have hdo2r : ∀ r p q : Nat,
            memNat r [x, y, z] = true → memNat p [x, y, z] = true → memNat q [x, y, z] = true →
            r ≠ p → r ≠ q → p ≠ q → memNat p F1 = true → memNat q F1 = true →
            1 ≤ sub2pair i1 i2 u r p q := by
          intro r p q hrx hpx hqx hrp hrq hpq fp1 fq1
          have ni1p := hne i1 mi1 p hpx; have ni1q := hne i1 mi1 q hqx
          have ni2p := hne i2 mi2 p hpx; have ni2q := hne i2 mi2 q hqx
          have hF1_eq := h4eq p1 s1 i1 i2 p q hs1_pos (by omega) ni1p ni1q ni2p ni2q hpq fi1 fi2 fp1 fq1
          have h22 : is4AP22U i1 i2 p q = true := is4AP22U_of_4ap hs1_pos (by omega) hpq hF1_eq
          -- Both u and r are NOT in F1 = {i1, i2, p, q}, so both u and r MUST be in F2!
          have hr_n1 : memNat r F1 = false := by
            rw [← hF1_eq]; simp only [memNat, Bool.or_false,
              beq_false_of_ne (hne i1 mi1 r hrx).symm, beq_false_of_ne (hne i2 mi2 r hrx).symm,
              beq_false_of_ne hrp, beq_false_of_ne hrq]
          have hu2 : memNat u F2 = true := by
            rcases hcov12 u (Or.inl mu) with h | h
            · rw [fu_n1] at h; cases h
            · exact h
          have hr2 : memNat r F2 = true := by
            rcases hcov12 r (Or.inr hrx) with h | h
            · rw [hr_n1] at h; cases h
            · exact h
          -- At least 2 of {i1, i2, p, q} lie in F2!
          have hcnt2' : (if memNat i1 F2 then 1 else 0) + (if memNat i2 F2 then 1 else 0) +
              (if memNat p F2 then 1 else 0) + (if memNat q F2 then 1 else 0) ≥ 2 := by
            have eI : (if memNat a F2 then 1 else 0) + (if memNat b F2 then 1 else 0) + (if memNat c F2 then 1 else 0) =
                (if memNat i1 F2 then 1 else 0) + (if memNat i2 F2 then 1 else 0) + (if memNat u F2 then 1 else 0) := by
              simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at mi1 mi2 mu
              rcases mi1 with rfl | rfl | rfl <;> rcases mi2 with rfl | rfl | rfl <;> rcases mu with rfl | rfl | rfl <;> omega
            have eJ : (if memNat x F2 then 1 else 0) + (if memNat y F2 then 1 else 0) + (if memNat z F2 then 1 else 0) =
                (if memNat r F2 then 1 else 0) + (if memNat p F2 then 1 else 0) + (if memNat q F2 then 1 else 0) := by
              simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hrx hpx hqx
              rcases hrx with rfl | rfl | rfl <;> rcases hpx with rfl | rfl | rfl <;> rcases hqx with rfl | rfl | rfl <;> omega
            simp only [hu2, hr2, ite_true] at eI eJ
            omega
          have hmk3 : ∀ v1 v2 : Nat, v1 ≠ v2 →
              memNat v1 [i1, i2, p, q] = true → memNat v2 [i1, i2, p, q] = true →
              memNat v1 F2 = true → memNat v2 F2 = true → is4AP3U u v1 v2 r = true := by
            intro v1 v2 hv12 mv1 mv2 fv1 fv2
            have huv1 : u ≠ v1 := fun e => by subst e; rw [hF1_eq, fu_n1] at mv1; cases mv1
            have huv2 : u ≠ v2 := fun e => by subst e; rw [hF1_eq, fu_n1] at mv2; cases mv2
            have hru : r ≠ u := (hne u mu r hrx).symm
            have hrv1 : r ≠ v1 := fun e => by subst e; rw [hF1_eq, hr_n1] at mv1; cases mv1
            have hrv2 : r ≠ v2 := fun e => by subst e; rw [hF1_eq, hr_n1] at mv2; cases mv2
            exact is4AP3U_of_4ap hs2_pos huv1 huv2 hv12 hru hrv1 hrv2
              (h4eq p2 s2 u v1 v2 r hs2_pos huv1 huv2 hru.symm hv12 hrv1.symm hrv2.symm hu2 fv1 fv2 hr2)
          dsimp only [sub2pair]
          rw [bInt_pos h22, Int.one_mul]
          have := bInt_nonneg (is4AP3U u i1 i2 r = true); have := bInt_nonneg (is4AP3U u i1 p r = true)
          have := bInt_nonneg (is4AP3U u i1 q r = true); have := bInt_nonneg (is4AP3U u i2 p r = true)
          have := bInt_nonneg (is4AP3U u i2 q r = true); have := bInt_nonneg (is4AP3U u p q r = true)
          cases fi1' : memNat i1 F2 <;> cases fi2' : memNat i2 F2 <;> cases fp' : memNat p F2 <;> cases fq' : memNat q F2
          all_goals simp [fi1', fi2', fp', fq'] at hcnt2'
          all_goals first
            | (rw [bInt_pos (hmk3 i1 i2 (by omega) (by simp [memNat]) (by simp [memNat]) fi1' fi2')]; omega)
            | (rw [bInt_pos (hmk3 i1 p ni1p (by simp [memNat]) (by simp [memNat]) fi1' fp')]; omega)
            | (rw [bInt_pos (hmk3 i1 q ni1q (by simp [memNat]) (by simp [memNat]) fi1' fq')]; omega)
            | (rw [bInt_pos (hmk3 i2 p ni2p (by simp [memNat]) (by simp [memNat]) fi2' fp')]; omega)
            | (rw [bInt_pos (hmk3 i2 q ni2q (by simp [memNat]) (by simp [memNat]) fi2' fq')]; omega)
            | (rw [bInt_pos (hmk3 p q hpq (by simp [memNat]) (by simp [memNat]) fp' fq')]; omega)
        have m1 := hsub2p_nn i1 i2 u x y z; have m2 := hsub2p_nn i1 i2 u y x z; have m3 := hsub2p_nn i1 i2 u z x y
        cases fx1 : memNat x F1 <;> cases fy1 : memNat y F1 <;> cases fz1 : memNat z F1
        all_goals simp [fx1, fy1, fz1] at hcntJ1
        · have := hdo2r x y z (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fy1 fz1; omega
        · have := hdo2r y x z (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fx1 fz1; omega
        · have := hdo2r z x y (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fx1 fy1; omega
        · have := hdo2r x y z (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) (by omega) fy1 fz1; omega
      have m1 := hsub2p_nn a b c x y z; have m2 := hsub2p_nn a b c y x z; have m3 := hsub2p_nn a b c z x y
      have m4 := hsub2p_nn a c b x y z; have m5 := hsub2p_nn a c b y x z; have m6 := hsub2p_nn a c b z x y
      have m7 := hsub2p_nn b c a x y z; have m8 := hsub2p_nn b c a y x z; have m9 := hsub2p_nn b c a z x y
      rcases hge2 with ⟨ha1, hb1⟩ | ⟨ha1, hc1⟩ | ⟨hb1, hc1⟩
      · have hc_n1 : memNat c F1 = false := by cases h : memNat c F1; rfl; exact absurd ⟨ha1, hb1, h⟩ hallI
        have := hdo2 a b c hab (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) ha1 hb1 hc_n1
        dsimp only [sub2] at *; omega
      · have hb_n1 : memNat b F1 = false := by cases h : memNat b F1; rfl; exact absurd ⟨ha1, h, hc1⟩ hallI
        have := hdo2 a c b (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) ha1 hc1 hb_n1
        dsimp only [sub2] at *; omega
      · have ha_n1 : memNat a F1 = false := by cases h : memNat a F1; rfl; exact absurd ⟨h, hb1, hc1⟩ hallI
        have := hdo2 b c a hbc (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by omega) (by omega) hb1 hc1 ha_n1
        dsimp only [sub2] at *; omega
  -- Pointwise bound: term ≤ 16 * ((sub1 x y z + sub1 y x z + sub1 z x y) + (sub2 x y z + sub2 y x z + sub2 z x y))!
  have hpt : ∀ x y z, x < y → y < z → z < N →
      (if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
          has4APList (unionRow3 (.three a b c) (.three x y z)) then
        absInt (deltaW N (.three a b c) (.three x y z)) else 0) ≤
      16 * ((sub1 x y z + sub1 y x z + sub1 z x y) + (sub2 x y z + sub2 y x z + sub2 z x y)) := by
    intro x y z hxy hyz _
    have hnn : 0 ≤ (sub1 x y z + sub1 y x z + sub1 z x y) + (sub2 x y z + sub2 y x z + sub2 z x y) := by
      have := hsub1_nn x y z; have := hsub1_nn y x z; have := hsub1_nn z x y
      have := hsub2_nn x y z; have := hsub2_nn y x z; have := hsub2_nn z x y; omega
    by_cases hcond : ((unionRow3 (.three a b c) (.three x y z)).length == 6 &&
        has4APList (unionRow3 (.three a b c) (.three x y z))) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hbd := deltaW_len6_4ap_bound (N := N) hab hbc hxy hyz hcond.1 hcond.2
      by_cases hdw0 : deltaW N (.three a b c) (.three x y z) = 0
      · rw [hdw0, absInt_zero]; omega
      · have hhit := hcover_hit x y z hxy hyz hcond.1 (hbd.2 hdw0)
        omega
    · rw [ite_eq_right hcond]; omega
  have hs := sumTriples_le hpt
  rw [sumTriples_mul_left, sumTriples_add_fn] at hs
  -- Bound sumTriples of sub1 by 2 * 36 = 72!
  have hsum1 : sumTriples N (fun x y z => sub1 x y z + sub1 y x z + sub1 z x y) ≤ 72 := by
    have hsp := sumTriples_split12_le (N := N) (f := sub1) (fun w p q _ _ _ => hsub1_nn w p q)
    have hinner : ∀ w, w < N → sumPairs N (fun p q => sub1 w p q) ≤ 36 * bInt (is4APTripleWith a b c w = true) := by
      intro w _
      dsimp only [sub1]
      rw [sumPairs_mul_left, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn]
      have p1 := sumPairs_is4AP22U_le_6 N a b; have p2 := sumPairs_is4AP22U_le_6 N a c
      have p3 := sumPairs_is4AP22U_le_6 N b c; have p4 := sumPairs_is4AP22U_le_6 N a w
      have p5 := sumPairs_is4AP22U_le_6 N b w; have p6 := sumPairs_is4AP22U_le_6 N c w
      have hb := bInt_nonneg (is4APTripleWith a b c w = true)
      have hle : sumPairs N (fun p q => bInt (is4AP22U a b p q = true)) +
          sumPairs N (fun p q => bInt (is4AP22U a c p q = true)) +
          sumPairs N (fun p q => bInt (is4AP22U b c p q = true)) +
          sumPairs N (fun p q => bInt (is4AP22U a w p q = true)) +
          sumPairs N (fun p q => bInt (is4AP22U b w p q = true)) +
          sumPairs N (fun p q => bInt (is4AP22U c w p q = true)) ≤ 36 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hle hb
      rw [Int.mul_comm _ 36] at hm; exact hm
    have hr := sumRange_le hinner
    rw [sumRange_mul_left] at hr
    have h2 := sumRange_is4APTripleWith_le_2 (N := N) hab hbc
    omega
  -- Bound sumTriples of sub2 by 3 * (6 * 12) = 216!
  have hsum2 : sumTriples N (fun x y z => sub2 x y z + sub2 y x z + sub2 z x y) ≤ 216 := by
    have hsp := sumTriples_split12_le (N := N) (f := sub2) (fun r p q _ _ _ => hsub2_nn r p q)
    have hpair_bd : ∀ i1 i2 u : Nat,
        sumRange N (fun r => sumPairs N (fun p q => sub2pair i1 i2 u r p q)) ≤ 72 := by
      intro i1 i2 u
      rw [← sumPairs_swap_sumRange]
      have hinner : ∀ p q, p < q → q < N →
          sumRange N (fun r => sub2pair i1 i2 u r p q) ≤ 12 * bInt (is4AP22U i1 i2 p q = true) := by
        intro p q _ _
        dsimp only [sub2pair]
        rw [sumRange_mul_left, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn]
        have r1 := sumRange_is4AP3U_le_2 N u i1 i2; have r2 := sumRange_is4AP3U_le_2 N u i1 p
        have r3 := sumRange_is4AP3U_le_2 N u i1 q; have r4 := sumRange_is4AP3U_le_2 N u i2 p
        have r5 := sumRange_is4AP3U_le_2 N u i2 q; have r6 := sumRange_is4AP3U_le_2 N u p q
        have hb := bInt_nonneg (is4AP22U i1 i2 p q = true)
        have hle : sumRange N (fun r => bInt (is4AP3U u i1 i2 r = true)) +
            sumRange N (fun r => bInt (is4AP3U u i1 p r = true)) +
            sumRange N (fun r => bInt (is4AP3U u i1 q r = true)) +
            sumRange N (fun r => bInt (is4AP3U u i2 p r = true)) +
            sumRange N (fun r => bInt (is4AP3U u i2 q r = true)) +
            sumRange N (fun r => bInt (is4AP3U u p q r = true)) ≤ 12 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle hb
        rw [Int.mul_comm _ 12] at hm; exact hm
      have hp := sumPairs_le hinner
      rw [sumPairs_mul_left] at hp
      have h6 := sumPairs_is4AP22U_le_6 N i1 i2
      omega
    have hsplit : sumRange N (fun r => sumPairs N (fun p q => sub2 r p q)) =
        sumRange N (fun r => sumPairs N (fun p q => sub2pair a b c r p q)) +
        sumRange N (fun r => sumPairs N (fun p q => sub2pair a c b r p q)) +
        sumRange N (fun r => sumPairs N (fun p q => sub2pair b c a r p q)) := by
      dsimp only [sub2]
      rw [sumRange_congr (fun _ _ => sumPairs_add_fn N _ _),
          sumRange_congr (fun _ _ => congrArg (· + _) (sumPairs_add_fn N _ _)),
          sumRange_add_fn, sumRange_add_fn]
    have b1 := hpair_bd a b c; have b2 := hpair_bd a c b; have b3 := hpair_bd b c a
    omega
  omega

/-- Row-sum bound for `(3,3)` `Q_1 + C_6` residual (diagonal `≤ 2`, non-disjoint `≤ 36`,
    disjoint+4AP `≤ 102`, mixed `C_6` `≤ 216`; total `≤ 356`). -/
theorem rowSum_33_q1c6_le_356 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumTriples N (fun x y z =>
      if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
         !(has4APList (unionRow3 (.three a b c) (.three x y z))) then
        mixedCompSum N a b c x y z
      else
        commonComp N a b c x y z) ≤ 356 := by
  -- Split into 4 disjoint buckets: (1) J = I (≤ 2), (2) J ≠ I & overlap (≤ 36),
  -- (3) disjoint & has4AP (≤ 102), (4) disjoint & ¬has4AP (mixedCompSum ≤ 216)!
  -- First prove mixedCompSum bound ≤ 216 over ALL triples!
  have hmixed : sumTriples N (fun x y z =>
      if (unionRow3 (.three a b c) (.three x y z)).length == 6 then
        mixedCompSum N a b c x y z
      else 0) ≤ 216 := by
    let term (p1 p2 q0 w p q : Nat) : Int :=
      bInt (w ≠ p1 ∧ w ≠ p2 ∧ p ≠ q0 ∧ q ≠ q0) *
      sumRange N (fun i => bInt (is4AP22U p1 p2 w i = true) * bInt (is4AP22U q0 i p q = true))
    have hterm_nn : ∀ p1 p2 q0 w p q, 0 ≤ term p1 p2 q0 w p q := by
      intro p1 p2 q0 w p q; dsimp only [term]
      exact Int.mul_nonneg (bInt_nonneg _) (sumRange_nonneg (fun _ _ => Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)))
    have hcc_le : ∀ p1 p2 q0 w p q : Nat, p1 < p2 → p < q →
        w ≠ p1 → w ≠ p2 → p ≠ q0 → q ≠ q0 →
        commonComp3 N p1 p2 w q0 p q ≤ term p1 p2 q0 w p q := by
      intro p1 p2 q0 w p q hp12 hpq hwp1 hwp2 hpq0 hqq0
      dsimp only [term]
      rw [bInt_pos ⟨hwp1, hwp2, hpq0, hqq0⟩, Int.one_mul]
      unfold commonComp3 commonComp
      have hs1 := sort3_strict (by omega : p1 ≠ p2) hwp1.symm hwp2.symm
      have hs2 := sort3_strict hpq0.symm hqq0.symm (by omega : p ≠ q)
      match he1 : sort3 p1 p2 w, he2 : sort3 q0 p q with
      | (a1, a2, a3), (b1, b2, b3) =>
        rw [he1] at hs1; rw [he2] at hs2
        apply sumRange_le; intro i _
        by_cases hboth : is4APTripleWith a1 a2 a3 i = true ∧ is4APTripleWith b1 b2 b3 i = true
        · rw [bInt_pos hboth]
          have hne1 := is4APTripleWith_ne hs1.1 hs1.2.1 hboth.1
          have hne2 := is4APTripleWith_ne hs2.1 hs2.2.1 hboth.2
          have h41 : has4APList (unionSorted [i] [a1, a2, a3]) = true := by
            rw [← is4APTripleWith_eq_has4AP_union hs1.1 hs1.2.1 hne1.1 hne1.2.1 hne1.2.2]; exact hboth.1
          have hlen1 : (unionSorted [i] [a1, a2, a3]).length = 4 := by
            have h := length_unionSorted_add_inter [i] [a1, a2, a3] trivial ⟨hs1.1, hs1.2.1, trivial⟩
            have hz : countBoth (fun u => memNat u [i]) (fun u => memNat u [a1, a2, a3]) (unionSorted [i] [a1, a2, a3]) = 0 := by
              have aux : ∀ L, countBoth (fun u => memNat u [i]) (fun u => memNat u [a1, a2, a3]) L = 0 := by
                intro L; induction L with
                | nil => rfl
                | cons u us ih =>
                  simp only [countBoth, ih]
                  by_cases hui : u = i
                  · subst hui; simp [memNat, beq_false_of_ne hne1.1, beq_false_of_ne hne1.2.1, beq_false_of_ne hne1.2.2]
                  · simp [memNat, beq_false_of_ne hui]
              exact aux _
            simp at h; omega
          obtain ⟨t1, d1, hd1, hu1⟩ := (is4APList_len4_iff (strictlySorted_unionSorted (show StrictlySorted [a1, a2, a3] from ⟨hs1.1, hs1.2.1, trivial⟩)) hlen1).mp h41
          have h42 : has4APList (unionSorted [i] [b1, b2, b3]) = true := by
            rw [← is4APTripleWith_eq_has4AP_union hs2.1 hs2.2.1 hne2.1 hne2.2.1 hne2.2.2]; exact hboth.2
          have hlen2 : (unionSorted [i] [b1, b2, b3]).length = 4 := by
            have h := length_unionSorted_add_inter [i] [b1, b2, b3] trivial ⟨hs2.1, hs2.2.1, trivial⟩
            have hz : countBoth (fun u => memNat u [i]) (fun u => memNat u [b1, b2, b3]) (unionSorted [i] [b1, b2, b3]) = 0 := by
              have aux : ∀ L, countBoth (fun u => memNat u [i]) (fun u => memNat u [b1, b2, b3]) L = 0 := by
                intro L; induction L with
                | nil => rfl
                | cons u us ih =>
                  simp only [countBoth, ih]
                  by_cases hui : u = i
                  · subst hui; simp [memNat, beq_false_of_ne hne2.1, beq_false_of_ne hne2.2.1, beq_false_of_ne hne2.2.2]
                  · simp [memNat, beq_false_of_ne hui]
              exact aux _
            simp at h; omega
          obtain ⟨t2, d2, hd2, hu2⟩ := (is4APList_len4_iff (strictlySorted_unionSorted (show StrictlySorted [b1, b2, b3] from ⟨hs2.1, hs2.2.1, trivial⟩)) hlen2).mp h42
          have hwi : w ≠ i := fun e => by
            have m1 : memNat i [a1, a2, a3] = true := by rw [hs1.2.2 i, ← e]; simp [memNat]
            simp [memNat, beq_false_of_ne hne1.1, beq_false_of_ne hne1.2.1, beq_false_of_ne hne1.2.2] at m1
          have hq0i : q0 ≠ i := fun e => by
            have m1 : memNat i [b1, b2, b3] = true := by rw [hs2.2.2 i, ← e]; simp [memNat]
            simp [memNat, beq_false_of_ne hne2.1, beq_false_of_ne hne2.2.1, beq_false_of_ne hne2.2.2] at m1
          have h22_1 : is4AP22U p1 p2 w i = true := by
            apply is4AP22U_of_4ap hd1 (by omega) hwi
            intro u; rw [← hu1, memNat_unionSorted, hs1.2.2 u]
            simp only [memNat, Bool.or_false]; cases u == i <;> cases u == p1 <;> cases u == p2 <;> cases u == w <;> rfl
          have h22_2 : is4AP22U q0 i p q = true := by
            apply is4AP22U_of_4ap hd2 hq0i (by omega)
            intro u; rw [← hu2, memNat_unionSorted, hs2.2.2 u]
            simp only [memNat, Bool.or_false]; cases u == i <;> cases u == q0 <;> cases u == p <;> cases u == q <;> rfl
          rw [bInt_pos h22_1, bInt_pos h22_2]; omega
        · rw [bInt_neg hboth]; exact Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)
    have hpt : ∀ x y z, x < y → y < z → z < N →
        (if (unionRow3 (.three a b c) (.three x y z)).length == 6 then mixedCompSum N a b c x y z else 0) ≤
        (term a b c x y z + term a b c y x z + term a b c z x y) +
        (term a c b x y z + term a c b y x z + term a c b z x y) +
        (term b c a x y z + term b c a y x z + term b c a z x y) := by
      intro x y z hxy hyz _
      have tnn : ∀ p1 p2 q0, 0 ≤ term p1 p2 q0 x y z + term p1 p2 q0 y x z + term p1 p2 q0 z x y :=
        fun p1 p2 q0 => by have := hterm_nn p1 p2 q0 x y z; have := hterm_nn p1 p2 q0 y x z; have := hterm_nn p1 p2 q0 z x y; omega
      by_cases hlen6 : (unionRow3 (.three a b c) (.three x y z)).length = 6
      · rw [ite_eq_left (beq_iff_eq.mpr hlen6)]
        have hdisj := disjoint_of_length_unionSorted
          (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
          (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩) hlen6
        have hne : ∀ u, memNat u [a, b, c] = true → ∀ v, memNat v [x, y, z] = true → v ≠ u := by
          intro u hu v hv e; subst e; have := hdisj v hu; rw [this] at hv; cases hv
        have nxa := hne a (by simp [memNat]) x (by simp [memNat])
        have nxb := hne b (by simp [memNat]) x (by simp [memNat])
        have nxc := hne c (by simp [memNat]) x (by simp [memNat])
        have nya := hne a (by simp [memNat]) y (by simp [memNat])
        have nyb := hne b (by simp [memNat]) y (by simp [memNat])
        have nyc := hne c (by simp [memNat]) y (by simp [memNat])
        have nza := hne a (by simp [memNat]) z (by simp [memNat])
        have nzb := hne b (by simp [memNat]) z (by simp [memNat])
        have nzc := hne c (by simp [memNat]) z (by simp [memNat])
        unfold mixedCompSum
        have c1 := hcc_le a b c x y z hab hyz nxa nxb nyc nzc
        have c2 := hcc_le a b c y x z hab (by omega) nya nyb nxc nzc
        have c3 := hcc_le a b c z x y hab hxy nza nzb nxc nyc
        have c4 := hcc_le a c b x y z (by omega) hyz nxa nxc nyb nzb
        have c5 := hcc_le a c b y x z (by omega) (by omega) nya nyc nxb nzb
        have c6 := hcc_le a c b z x y (by omega) hxy nza nzc nxb nyb
        have c7 := hcc_le b c a x y z hbc hyz nxb nxc nya nza
        have c8 := hcc_le b c a y x z hbc (by omega) nyb nyc nxa nza
        have c9 := hcc_le b c a z x y hbc hxy nzb nzc nxa nya
        omega
      · rw [ite_eq_right (by simp [beq_false_of_ne hlen6])]
        have := tnn a b c; have := tnn a c b; have := tnn b c a; omega
    have hpair_bd : ∀ p1 p2 q0 : Nat,
        sumTriples N (fun x y z => term p1 p2 q0 x y z + term p1 p2 q0 y x z + term p1 p2 q0 z x y) ≤ 72 := by
      intro p1 p2 q0
      have hsp := sumTriples_split12_le (N := N) (f := term p1 p2 q0) (fun w p q _ _ _ => hterm_nn p1 p2 q0 w p q)
      have hbound : sumRange N (fun w => sumPairs N (fun p q => term p1 p2 q0 w p q)) ≤ 72 := by
        have hstep1 : ∀ w, w < N →
            sumPairs N (fun p q => term p1 p2 q0 w p q) ≤
            6 * sumRange N (fun i => bInt (is4AP22U p1 p2 w i = true)) := by
          intro w _
          have hle1 : sumPairs N (fun p q => term p1 p2 q0 w p q) ≤
              sumPairs N (fun p q => sumRange N (fun i => bInt (is4AP22U p1 p2 w i = true) * bInt (is4AP22U q0 i p q = true))) := by
            apply sumPairs_le; intro p q _ _; dsimp only [term]
            have hnn := sumRange_nonneg (N := N) (fun i _ => Int.mul_nonneg (bInt_nonneg (is4AP22U p1 p2 w i = true)) (bInt_nonneg (is4AP22U q0 i p q = true)))
            by_cases hc : w ≠ p1 ∧ w ≠ p2 ∧ p ≠ q0 ∧ q ≠ q0
            · rw [bInt_pos hc, Int.one_mul]; exact Int.le_refl _
            · rw [bInt_neg hc, Int.zero_mul]; exact hnn
          rw [sumPairs_swap_sumRange] at hle1
          have hle2 : sumRange N (fun i => sumPairs N (fun p q => bInt (is4AP22U p1 p2 w i = true) * bInt (is4AP22U q0 i p q = true))) ≤
              sumRange N (fun i => 6 * bInt (is4AP22U p1 p2 w i = true)) := by
            apply sumRange_le; intro i _
            rw [sumPairs_mul_left]
            have h6 := sumPairs_is4AP22U_le_6 N q0 i
            have hb := bInt_nonneg (is4AP22U p1 p2 w i = true)
            have hm := Int.mul_le_mul_of_nonneg_left h6 hb
            have hcomm : bInt (is4AP22U p1 p2 w i = true) * 6 = 6 * bInt (is4AP22U p1 p2 w i = true) := Int.mul_comm _ _
            rw [hcomm] at hm; exact hm
          rw [sumRange_mul_left] at hle2; omega
        have hsumw := sumRange_le hstep1
        rw [sumRange_mul_left] at hsumw
        -- Bound sumRange w (sumRange i (bInt (is4AP22U p1 p2 w i = true))) ≤ 2 * 6 = 12!
        have h12 : sumRange N (fun w => sumRange N (fun i => bInt (is4AP22U p1 p2 w i = true))) ≤ 12 := by
          have hsym : ∀ w i, w < N → i < N →
              bInt (is4AP22U p1 p2 w i = true) =
              if w < i then bInt (is4AP22U p1 p2 w i = true)
              else if i < w then bInt (is4AP22U p1 p2 i w = true)
              else 0 := by
            intro w i _ _
            by_cases h1 : w < i
            · rw [ite_eq_left h1]
            · by_cases h2 : i < w
              · rw [ite_eq_right h1, ite_eq_left h2]
                congr 1; unfold is4AP22U
                have e1 : (w != i) = (i != w) := by rw [bne_iff_ne.mpr (by omega : w ≠ i), bne_iff_ne.mpr (by omega : i ≠ w)]
                have e2 : sort2 w i = sort2 i w := by unfold sort2; rw [ite_eq_right h1, ite_eq_left h2]
                rw [e1, e2]
              · have heq : w = i := by omega
                subst heq; rw [ite_eq_right h1, ite_eq_right h2]; simp [is4AP22U, bInt]
          rw [sumRange_congr (fun w hw => sumRange_congr (fun i hi => hsym w i hw hi)),
              sumRange_sumRange_symm_eq]
          have h6 := sumPairs_is4AP22U_le_6 N p1 p2
          omega
        omega
      omega
    have hs := sumTriples_le hpt
    rw [sumTriples_add_fn, sumTriples_add_fn] at hs
    have b1 := hpair_bd a b c; have b2 := hpair_bd a c b; have b3 := hpair_bd b c a
    omega
  -- Now bound sumTriples of commonComp on (J = I) + (J ≠ I, len ≤ 5) + (len = 6, has4AP) by 2 + 36 + 102 = 140!
  -- Swap `i` to the outside!
  have hcc_rest : sumTriples N (fun x y z =>
      if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
         !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
      else commonComp N a b c x y z) ≤ 140 := by
    have hswap : sumTriples N (fun x y z =>
        if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
           !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
        else commonComp N a b c x y z) =
        sumRange N (fun i =>
          bInt (is4APTripleWith a b c i = true) *
          sumTriples N (fun x y z =>
            if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
               !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
            else bInt (is4APTripleWith x y z i = true))) := by
      have hrew : ∀ x y z,
          (if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
              !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
           else commonComp N a b c x y z) =
          sumRange N (fun i =>
            bInt (is4APTripleWith a b c i = true) *
            (if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
                !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
             else bInt (is4APTripleWith x y z i = true))) := by
        intro x y z
        by_cases hcond : ((unionRow3 (.three a b c) (.three x y z)).length == 6 &&
            !(has4APList (unionRow3 (.three a b c) (.three x y z)))) = true
        · rw [ite_eq_left hcond]; symm
          exact sumRange_eq_zero (fun i _ => by rw [ite_eq_left hcond, Int.mul_zero])
        · rw [ite_eq_right hcond]; unfold commonComp
          apply sumRange_congr; intro i _
          rw [ite_eq_right hcond]
          by_cases h1 : is4APTripleWith a b c i = true <;>
          by_cases h2 : is4APTripleWith x y z i = true <;> simp [bInt, h1, h2]
      rw [sumTriples_congr (fun x y z _ _ _ => hrew x y z), sumTriples_swap_sumRange]
      apply sumRange_congr; intro i _
      rw [sumTriples_mul_left]
    rw [hswap]
    -- For each i with is4APTripleWith a b c i = true, bound the inner sumTriples by 1 + 18 + 12 + 36 + 3 = 70!
    have hinner : ∀ i, i < N →
        bInt (is4APTripleWith a b c i = true) *
        sumTriples N (fun x y z =>
          if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
             !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
          else bInt (is4APTripleWith x y z i = true)) ≤
        70 * bInt (is4APTripleWith a b c i = true) := by
      intro i _
      by_cases hi : is4APTripleWith a b c i = true
      · rw [bInt_pos hi, Int.one_mul, Int.mul_one]
        have hni := is4APTripleWith_ne hab hbc hi
        -- Helper: if is4APTripleWith x y z i = true and u ∈ {x, y, z}, then is4AP22U u i (other two) = true!
        have hcomp22 : ∀ x y z u p q : Nat, x < y → y < z →
            is4APTripleWith x y z i = true → p < q →
            (∀ w, memNat w [u, p, q] = memNat w [x, y, z]) →
            is4AP22U u i p q = true := by
          intro x y z u p q hxy hyz hti hpq hmx
          have hne := is4APTripleWith_ne hxy hyz hti
          have h4 : has4APList (unionSorted [i] [x, y, z]) = true := by
            rw [← is4APTripleWith_eq_has4AP_union hxy hyz hne.1 hne.2.1 hne.2.2]; exact hti
          have hlen : (unionSorted [i] [x, y, z]).length = 4 := by
            have h := length_unionSorted_add_inter [i] [x, y, z] trivial ⟨hxy, hyz, trivial⟩
            have hz : countBoth (fun w => memNat w [i]) (fun w => memNat w [x, y, z]) (unionSorted [i] [x, y, z]) = 0 := by
              have aux : ∀ L, countBoth (fun w => memNat w [i]) (fun w => memNat w [x, y, z]) L = 0 := by
                intro L; induction L with
                | nil => rfl
                | cons w ws ih =>
                  simp only [countBoth, ih]
                  by_cases hwi : w = i
                  · subst hwi; simp [memNat, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2]
                  · simp [memNat, beq_false_of_ne hwi]
              exact aux _
            simp at h; omega
          obtain ⟨t, d, hd, hu⟩ := (is4APList_len4_iff (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)) hlen).mp h4
          have hui : u ≠ i := fun e => by
            have m1 : memNat i [x, y, z] = true := by rw [← hmx i, e]; simp [memNat]
            simp [memNat, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2] at m1
          apply is4AP22U_of_4ap hd hui (by omega)
          intro w; rw [← hu, memNat_unionSorted, ← hmx w]
          simp only [memNat, Bool.or_false]; cases w == i <;> cases w == u <;> cases w == p <;> cases w == q <;> rfl
        -- Helper: if is4APTripleWith x y z i = true and p, q ∈ {x, y, z} and r = third, then is4AP3U i p q r = true!
        have hcomp3 : ∀ x y z r p q : Nat, x < y → y < z →
            is4APTripleWith x y z i = true → p < q → r ≠ p → r ≠ q →
            (∀ w, memNat w [r, p, q] = memNat w [x, y, z]) →
            is4AP3U i p q r = true := by
          intro x y z r p q hxy hyz hti hpq hrp hrq hmx
          have hne := is4APTripleWith_ne hxy hyz hti
          have h4 : has4APList (unionSorted [i] [x, y, z]) = true := by
            rw [← is4APTripleWith_eq_has4AP_union hxy hyz hne.1 hne.2.1 hne.2.2]; exact hti
          have hlen : (unionSorted [i] [x, y, z]).length = 4 := by
            have h := length_unionSorted_add_inter [i] [x, y, z] trivial ⟨hxy, hyz, trivial⟩
            have hz : countBoth (fun w => memNat w [i]) (fun w => memNat w [x, y, z]) (unionSorted [i] [x, y, z]) = 0 := by
              have aux : ∀ L, countBoth (fun w => memNat w [i]) (fun w => memNat w [x, y, z]) L = 0 := by
                intro L; induction L with
                | nil => rfl
                | cons w ws ih =>
                  simp only [countBoth, ih]
                  by_cases hwi : w = i
                  · subst hwi; simp [memNat, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2]
                  · simp [memNat, beq_false_of_ne hwi]
              exact aux _
            simp at h; omega
          obtain ⟨t, d, hd, hu⟩ := (is4APList_len4_iff (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)) hlen).mp h4
          have hpi : p ≠ i := fun e => by
            have m1 : memNat i [x, y, z] = true := by rw [← hmx i, e]; simp [memNat]
            simp [memNat, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2] at m1
          have hqi : q ≠ i := fun e => by
            have m1 : memNat i [x, y, z] = true := by rw [← hmx i, e]; simp [memNat]
            simp [memNat, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2] at m1
          have hri : r ≠ i := fun e => by
            have m1 : memNat i [x, y, z] = true := by rw [← hmx i, e]; simp [memNat]
            simp [memNat, beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2] at m1
          apply is4AP3U_of_4ap hd hpi.symm hqi.symm (by omega) hri hrp hrq
          intro w; rw [← hu, memNat_unionSorted, ← hmx w]
          simp only [memNat, Bool.or_false]; cases w == i <;> cases w == r <;> cases w == p <;> cases w == q <;> rfl
        -- Define the 4 bounding expressions (sum ≤ 1 + 18 + 12 + 36 + 3 = 70):
        let ovPart (x y z : Nat) : Int :=
          ((if x = a then bInt (is4AP22U a i y z = true) else 0) +
           (if y = a then bInt (is4AP22U a i x z = true) else 0) +
           (if z = a then bInt (is4AP22U a i x y = true) else 0)) +
          ((if x = b then bInt (is4AP22U b i y z = true) else 0) +
           (if y = b then bInt (is4AP22U b i x z = true) else 0) +
           (if z = b then bInt (is4AP22U b i x y = true) else 0)) +
          ((if x = c then bInt (is4AP22U c i y z = true) else 0) +
           (if y = c then bInt (is4AP22U c i x z = true) else 0) +
           (if z = c then bInt (is4AP22U c i x y = true) else 0))
        let d3f (w p q : Nat) : Int := bInt (is4APTripleWith a b c w = true) * bInt (is4AP22U w i p q = true)
        let d2f (r p q : Nat) : Int :=
          (bInt (is4AP22U a b p q = true) + bInt (is4AP22U a c p q = true) + bInt (is4AP22U b c p q = true)) *
          bInt (is4AP3U i p q r = true)
        let d1Part (x y z : Nat) : Int :=
          bInt (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z a = true) +
          bInt (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true) +
          bInt (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true)
        have hov_nn : ∀ x y z, 0 ≤ ovPart x y z := by
          intro x y z; dsimp only [ovPart]
          have := ite_bInt_nonneg (x = a) (is4AP22U a i y z = true); have := ite_bInt_nonneg (y = a) (is4AP22U a i x z = true); have := ite_bInt_nonneg (z = a) (is4AP22U a i x y = true)
          have := ite_bInt_nonneg (x = b) (is4AP22U b i y z = true); have := ite_bInt_nonneg (y = b) (is4AP22U b i x z = true); have := ite_bInt_nonneg (z = b) (is4AP22U b i x y = true)
          have := ite_bInt_nonneg (x = c) (is4AP22U c i y z = true); have := ite_bInt_nonneg (y = c) (is4AP22U c i x z = true); have := ite_bInt_nonneg (z = c) (is4AP22U c i x y = true); omega
        have hd3_nn : ∀ w p q, 0 ≤ d3f w p q := fun w p q => Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)
        have hd2_nn : ∀ r p q, 0 ≤ d2f r p q := fun r p q =>
          Int.mul_nonneg (by have := bInt_nonneg (is4AP22U a b p q = true); have := bInt_nonneg (is4AP22U a c p q = true); have := bInt_nonneg (is4AP22U b c p q = true); omega)
            (bInt_nonneg _)
        have hd1_nn : ∀ x y z, 0 ≤ d1Part x y z := fun x y z => by
          dsimp only [d1Part]
          have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z a = true)
          have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true)
          have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true); omega
        -- Pointwise cover for every triple x < y < z < N!
        have hpt : ∀ x y z, x < y → y < z → z < N →
            (if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
                !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
             else bInt (is4APTripleWith x y z i = true)) ≤
            ovPart x y z + (d3f x y z + d3f y x z + d3f z x y) +
            (d2f x y z + d2f y x z + d2f z x y) + d1Part x y z := by
          intro x y z hxy hyz _
          have n0 := hov_nn x y z
          have n1 := hd3_nn x y z; have n2 := hd3_nn y x z; have n3 := hd3_nn z x y
          have n4 := hd2_nn x y z; have n5 := hd2_nn y x z; have n6 := hd2_nn z x y
          have n7 := hd1_nn x y z
          by_cases hskip : ((unionRow3 (.three a b c) (.three x y z)).length == 6 &&
              !(has4APList (unionRow3 (.three a b c) (.three x y z)))) = true
          · rw [ite_eq_left hskip]; omega
          · rw [ite_eq_right hskip]
            by_cases hti : is4APTripleWith x y z i = true
            · rw [bInt_pos hti]
              -- Case A: overlap with {a, b, c} (including J = I!) -> ovPart x y z ≥ 1!
              by_cases hlen6 : (unionRow3 (.three a b c) (.three x y z)).length = 6
              · -- Disjoint! Since ¬hskip, has4APList (unionRow3 I J) = true!
                have h4U : has4APList (unionRow3 (.three a b c) (.three x y z)) = true := by
                  cases hh : has4APList (unionRow3 (.three a b c) (.three x y z)) with
                  | true => rfl
                  | false => exfalso; apply hskip; simp [hlen6, hh]
                have hdisj := disjoint_of_length_unionSorted
                  (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
                  (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩) hlen6
                have hne : ∀ u, memNat u [a, b, c] = true → ∀ v, memNat v [x, y, z] = true → u ≠ v := by
                  intro u hu v hv e; subst e; have := hdisj u hu; rw [this] at hv; cases hv
                obtain ⟨t, s, hs_pos, m0, m1, m2, m3⟩ := has4APList_sound h4U
                let F := [t, t + s, t + 2 * s, t + 3 * s]
                have hfsub : ∀ w, memNat w F = true → w = a ∨ w = b ∨ w = c ∨ w = x ∨ w = y ∨ w = z := by
                  intro w hw
                  have hU : memNat w (unionRow3 (.three a b c) (.three x y z)) = true := by
                    simp only [F, memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw
                    rcases hw with rfl | rfl | rfl | rfl <;> assumption
                  unfold unionRow3 at hU; rw [memNat_unionSorted] at hU
                  simp only [Row3.toList, memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hU; omega
                have h4eq : ∀ v0 v1 v2 v3 : Nat,
                    v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
                    memNat v0 F = true → memNat v1 F = true → memNat v2 F = true → memNat v3 F = true →
                    ∀ w, memNat w [v0, v1, v2, v3] = memNat w F :=
                  fun v0 v1 v2 v3 n01 n02 n03 n12 n13 n23 f0 f1 f2 f3 =>
                    mem4_eq_of_distinct t s v0 v1 v2 v3 n01 n02 n03 n12 n13 n23 f0 f1 f2 f3
                have hcnt4 : (if memNat a F then 1 else 0) + (if memNat b F then 1 else 0) + (if memNat c F then 1 else 0) +
                    (if memNat x F then 1 else 0) + (if memNat y F then 1 else 0) + (if memNat z F then 1 else 0) ≥ 4 :=
                  count6_4ap_ge_4 t s a b c x y z hs_pos hfsub
                -- Now split on (fa, fb, fc, fx, fy, fz):
                --  * |F ∩ I| = 3 (1 in J): hits d3f!
                --  * |F ∩ I| = 2 (2 in J): hits d2f!
                --  * |F ∩ I| = 1 (3 in J): hits d1Part!
                have hhit3 : ∀ w p q : Nat, p < q →
                    memNat w [x, y, z] = true → (∀ u, memNat u [w, p, q] = memNat u [x, y, z]) →
                    memNat a F = true → memNat b F = true → memNat c F = true → memNat w F = true →
                    1 ≤ d3f w p q := by
                  intro w p q hpq hwx hmx fa fb fc fw
                  have hwa := (hne a (by simp [memNat]) w hwx).symm
                  have hwb := (hne b (by simp [memNat]) w hwx).symm
                  have hwc := (hne c (by simp [memNat]) w hwx).symm
                  have h3u := is4AP3U_of_4ap hs_pos (by omega) (by omega) (by omega) hwa hwb hwc
                    (h4eq a b c w (by omega) (by omega) hwa.symm (by omega) hwb.symm hwc.symm fa fb fc fw)
                  unfold is4AP3U at h3u; rw [sort3_of_sorted hab hbc] at h3u
                  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h3u
                  have h22 := hcomp22 x y z w p q hxy hyz hti hpq hmx
                  dsimp only [d3f]; rw [bInt_pos h3u.2, bInt_pos h22]; omega
                have hhit2 : ∀ i1 i2 r p q : Nat, i1 < i2 → p < q → r ≠ p → r ≠ q →
                    memNat i1 [a, b, c] = true → memNat i2 [a, b, c] = true →
                    memNat p [x, y, z] = true → memNat q [x, y, z] = true →
                    (∀ u, memNat u [r, p, q] = memNat u [x, y, z]) →
                    memNat i1 F = true → memNat i2 F = true → memNat p F = true → memNat q F = true →
                    is4AP22U i1 i2 p q = true ∧ is4AP3U i p q r = true := by
                  intro i1 i2 r p q hi12 hpq hrp hrq mi1 mi2 mp mq hmx fi1 fi2 fp fq
                  refine ⟨is4AP22U_of_4ap hs_pos (by omega) (by omega)
                    (h4eq i1 i2 p q (by omega) (hne i1 mi1 p mp) (hne i1 mi1 q mq) (hne i2 mi2 p mp) (hne i2 mi2 q mq) (by omega) fi1 fi2 fp fq),
                    hcomp3 x y z r p q hxy hyz hti hpq hrp hrq hmx⟩
                have hhit1 : ∀ u : Nat, memNat u [a, b, c] = true →
                    memNat u F = true → memNat x F = true → memNat y F = true → memNat z F = true →
                    is4APTripleWith x y z u = true := by
                  intro u mu fu fx fy fz
                  have hux := hne u mu x (by simp [memNat]); have huy := hne u mu y (by simp [memNat]); have huz := hne u mu z (by simp [memNat])
                  have h3u := is4AP3U_of_4ap hs_pos (by omega) (by omega) (by omega) hux huy huz
                    (h4eq x y z u (by omega) (by omega) hux.symm (by omega) huy.symm huz.symm fx fy fz fu)
                  unfold is4AP3U at h3u; rw [sort3_of_sorted hxy hyz] at h3u
                  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h3u; exact h3u.2
                cases fa : memNat a F <;> cases fb : memNat b F <;> cases fc : memNat c F <;>
                cases fx : memNat x F <;> cases fy : memNat y F <;> cases fz : memNat z F
                all_goals simp [fa, fb, fc, fx, fy, fz] at hcnt4
                -- 15 surviving cases with ≥ 4 trues (3+1, 2+2, 1+3, plus ≥5 trues):
                · -- c, x, y, z
                  have hc4 := hhit1 c (by simp [memNat]) fc fx fy fz
                  have h12 := And.intro hti hc4
                  dsimp only [d1Part]; rw [bInt_pos h12]; have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z a = true); have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true); omega
                · -- b, x, y, z
                  have hb4 := hhit1 b (by simp [memNat]) fb fx fy fz
                  have h12 := And.intro hti hb4
                  dsimp only [d1Part]; rw [bInt_pos h12]; have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z a = true); have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true); omega
                · -- b, c, y, z
                  have ⟨h22, h3⟩ := hhit2 b c x y z hbc hyz (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun _ => rfl) fb fc fy fz
                  have hd2x : 1 ≤ d2f x y z := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a b y z = true); have := bInt_nonneg (is4AP22U a c y z = true); omega
                  omega
                · -- b, c, x, z
                  have ⟨h22, h3⟩ := hhit2 b c y x z hbc (by omega) (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fb fc fx fz
                  have hd2y : 1 ≤ d2f y x z := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a b x z = true); have := bInt_nonneg (is4AP22U a c x z = true); omega
                  omega
                · -- b, c, x, y
                  have ⟨h22, h3⟩ := hhit2 b c z x y hbc hxy (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fb fc fx fy
                  have hd2z : 1 ≤ d2f z x y := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a b x y = true); have := bInt_nonneg (is4AP22U a c x y = true); omega
                  omega
                · -- b, c, x, y, z
                  have hb4 := hhit1 b (by simp [memNat]) fb fx fy fz
                  have h12 := And.intro hti hb4
                  dsimp only [d1Part]; rw [bInt_pos h12]; have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z a = true); have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true); omega
                · -- a, x, y, z
                  have ha4 := hhit1 a (by simp [memNat]) fa fx fy fz
                  dsimp only [d1Part]; rw [bInt_pos ⟨hti, ha4⟩]; have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true); have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true); omega
                · -- a, c, y, z
                  have ⟨h22, h3⟩ := hhit2 a c x y z (by omega) hyz (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun _ => rfl) fa fc fy fz
                  have hd2x : 1 ≤ d2f x y z := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a b y z = true); have := bInt_nonneg (is4AP22U b c y z = true); omega
                  omega
                · -- a, c, x, z
                  have ⟨h22, h3⟩ := hhit2 a c y x z (by omega) (by omega) (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fc fx fz
                  have hd2y : 1 ≤ d2f y x z := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a b x z = true); have := bInt_nonneg (is4AP22U b c x z = true); omega
                  omega
                · -- a, c, x, y
                  have ⟨h22, h3⟩ := hhit2 a c z x y (by omega) hxy (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fc fx fy
                  have hd2z : 1 ≤ d2f z x y := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a b x y = true); have := bInt_nonneg (is4AP22U b c x y = true); omega
                  omega
                · -- a, c, x, y, z
                  have ha4 := hhit1 a (by simp [memNat]) fa fx fy fz
                  dsimp only [d1Part]; rw [bInt_pos ⟨hti, ha4⟩]; have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true); have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true); omega
                · -- a, b, y, z
                  have ⟨h22, h3⟩ := hhit2 a b x y z hab hyz (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun _ => rfl) fa fb fy fz
                  have hd2x : 1 ≤ d2f x y z := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a c y z = true); have := bInt_nonneg (is4AP22U b c y z = true); omega
                  omega
                · -- a, b, x, z
                  have ⟨h22, h3⟩ := hhit2 a b y x z hab (by omega) (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fb fx fz
                  have hd2y : 1 ≤ d2f y x z := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a c x z = true); have := bInt_nonneg (is4AP22U b c x z = true); omega
                  omega
                · -- a, b, x, y
                  have ⟨h22, h3⟩ := hhit2 a b z x y hab hxy (by omega) (by omega) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fb fx fy
                  have hd2z : 1 ≤ d2f z x y := by dsimp only [d2f]; rw [bInt_pos h22, bInt_pos h3]; have := bInt_nonneg (is4AP22U a c x y = true); have := bInt_nonneg (is4AP22U b c x y = true); omega
                  omega
                · -- a, b, x, y, z
                  have ha4 := hhit1 a (by simp [memNat]) fa fx fy fz
                  dsimp only [d1Part]; rw [bInt_pos ⟨hti, ha4⟩]; have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true); have := bInt_nonneg (is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true); omega
                · -- a, b, c, z
                  have := hhit3 z x y hxy (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fb fc fz; omega
                · -- a, b, c, y
                  have := hhit3 y x z (by omega) (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fb fc fy; omega
                · -- a, b, c, y, z
                  have := hhit3 z x y hxy (by simp [memNat]) (fun w => by simp [memNat]; cases w == x <;> cases w == y <;> cases w == z <;> rfl) fa fb fc fz; omega
                · -- a, b, c, x
                  have := hhit3 x y z hyz (by simp [memNat]) (fun _ => rfl) fa fb fc fx; omega
                · -- a, b, c, x, z
                  have := hhit3 x y z hyz (by simp [memNat]) (fun _ => rfl) fa fb fc fx; omega
                · -- a, b, c, x, y
                  have := hhit3 x y z hyz (by simp [memNat]) (fun _ => rfl) fa fb fc fx; omega
                · -- a, b, c, x, y, z
                  have := hhit3 x y z hyz (by simp [memNat]) (fun _ => rfl) fa fb fc fx; omega
              · -- Non-disjoint (length < 6 -> I ∩ J nonempty!) -> ovPart x y z ≥ 1!
                have hov : memNat x [a, b, c] = true ∨ memNat y [a, b, c] = true ∨ memNat z [a, b, c] = true := by
                  have hcb_pos : 0 < countBoth (fun w => memNat w [a, b, c]) (fun w => memNat w [x, y, z]) (unionSorted [a, b, c] [x, y, z]) := by
                    have hl := length_unionSorted_add_inter [a, b, c] [x, y, z] ⟨hab, hbc, trivial⟩ ⟨hxy, hyz, trivial⟩
                    simp only [List.length_cons, List.length_nil] at hl
                    dsimp only [unionRow3, Row3.toList] at hlen6; omega
                  cases hx : memNat x [a, b, c] <;> cases hy : memNat y [a, b, c] <;> cases hz : memNat z [a, b, c]
                  · exfalso
                    have hdisj : ∀ w, memNat w [a, b, c] = true → memNat w [x, y, z] = false := by
                      intro w hw
                      by_cases hwx : memNat w [x, y, z] = true
                      · simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hwx
                        rcases hwx with rfl | rfl | rfl
                        · rw [hw] at hx; cases hx
                        · rw [hw] at hy; cases hy
                        · rw [hw] at hz; cases hz
                      · exact Bool.eq_false_iff.mpr hwx
                    rw [countBoth_eq_zero_of_disj _ _ hdisj] at hcb_pos; omega
                  all_goals simp
                have := ite_bInt_nonneg (x = a) (is4AP22U a i y z = true); have := ite_bInt_nonneg (y = a) (is4AP22U a i x z = true); have := ite_bInt_nonneg (z = a) (is4AP22U a i x y = true)
                have := ite_bInt_nonneg (x = b) (is4AP22U b i y z = true); have := ite_bInt_nonneg (y = b) (is4AP22U b i x z = true); have := ite_bInt_nonneg (z = b) (is4AP22U b i x y = true)
                have := ite_bInt_nonneg (x = c) (is4AP22U c i y z = true); have := ite_bInt_nonneg (y = c) (is4AP22U c i x z = true); have := ite_bInt_nonneg (z = c) (is4AP22U c i x y = true)
                dsimp only [ovPart]
                rcases hov with hx | hy | hz
                · have hk := hcomp22 x y z x y z hxy hyz hti hyz (fun _ => rfl)
                  simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx
                  rcases hx with h1 | h1 | h1 <;> (rw [h1] at hk; rw [ite_eq_left h1, bInt_pos hk]; omega)
                · have hk := hcomp22 x y z y x z hxy hyz hti (by omega) (memNat_swap12 x y z)
                  simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hy
                  rcases hy with h1 | h1 | h1 <;> (rw [h1] at hk; rw [ite_eq_left h1, bInt_pos hk]; omega)
                · have hk := hcomp22 x y z z x y hxy hyz hti hxy (memNat_rot3 x y z)
                  simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz
                  rcases hz with h1 | h1 | h1 <;> (rw [h1] at hk; rw [ite_eq_left h1, bInt_pos hk]; omega)
            · rw [bInt_neg hti]; omega
        have hs := sumTriples_le hpt
        rw [sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn] at hs
        -- Bound 1: ovPart ≤ 3 * 6 = 18! (Note: this already includes J = I too, so total is 18 + 12 + 36 + 3 = 69 ≤ 70!)
        have b_ov : sumTriples N ovPart ≤ 18 := by
          dsimp only [ovPart]
          rw [sumTriples_add_fn, sumTriples_add_fn]
          have fa := sumTriples_fixOne_le (N := N) (u := a) (g := fun p q => bInt (is4AP22U a i p q = true)) (fun _ _ _ _ => bInt_nonneg _)
          have fb := sumTriples_fixOne_le (N := N) (u := b) (g := fun p q => bInt (is4AP22U b i p q = true)) (fun _ _ _ _ => bInt_nonneg _)
          have fc := sumTriples_fixOne_le (N := N) (u := c) (g := fun p q => bInt (is4AP22U c i p q = true)) (fun _ _ _ _ => bInt_nonneg _)
          have p1 := sumPairs_is4AP22U_le_6 N a i; have p2 := sumPairs_is4AP22U_le_6 N b i; have p3 := sumPairs_is4AP22U_le_6 N c i
          omega
        -- Bound 2: d3f ≤ 2 * 6 = 12!
        have b_d3 : sumTriples N (fun x y z => d3f x y z + d3f y x z + d3f z x y) ≤ 12 := by
          have hsp := sumTriples_split12_le (N := N) (f := d3f) (fun w p q _ _ _ => hd3_nn w p q)
          have hin : ∀ w, w < N → sumPairs N (fun p q => d3f w p q) ≤ 6 * bInt (is4APTripleWith a b c w = true) := by
            intro w _; dsimp only [d3f]; rw [sumPairs_mul_left]
            have hm := Int.mul_le_mul_of_nonneg_left (sumPairs_is4AP22U_le_6 N w i) (bInt_nonneg (is4APTripleWith a b c w = true))
            rw [Int.mul_comm _ 6] at hm; exact hm
          have hr := sumRange_le hin
          rw [sumRange_mul_left] at hr
          have h2 := sumRange_is4APTripleWith_le_2 (N := N) hab hbc
          omega
        -- Bound 3: d2f ≤ 3 * 6 * 2 = 36!
        have b_d2 : sumTriples N (fun x y z => d2f x y z + d2f y x z + d2f z x y) ≤ 36 := by
          have hsp := sumTriples_split12_le (N := N) (f := d2f) (fun r p q _ _ _ => hd2_nn r p q)
          rw [← sumPairs_swap_sumRange] at hsp
          have hin : ∀ p q, p < q → q < N → sumRange N (fun r => d2f r p q) ≤
              2 * (bInt (is4AP22U a b p q = true) + bInt (is4AP22U a c p q = true) + bInt (is4AP22U b c p q = true)) := by
            intro p q _ _; dsimp only [d2f]; rw [sumRange_mul_left]
            have hnn : 0 ≤ bInt (is4AP22U a b p q = true) + bInt (is4AP22U a c p q = true) + bInt (is4AP22U b c p q = true) := by
              have := bInt_nonneg (is4AP22U a b p q = true); have := bInt_nonneg (is4AP22U a c p q = true); have := bInt_nonneg (is4AP22U b c p q = true); omega
            have hm := Int.mul_le_mul_of_nonneg_left (sumRange_is4AP3U_le_2 N i p q) hnn
            rw [Int.mul_comm _ 2] at hm; exact hm
          have hp := sumPairs_le hin
          rw [sumPairs_mul_left, sumPairs_add_fn, sumPairs_add_fn] at hp
          have p1 := sumPairs_is4AP22U_le_6 N a b; have p2 := sumPairs_is4AP22U_le_6 N a c; have p3 := sumPairs_is4AP22U_le_6 N b c
          omega
        -- Bound 4: d1Part ≤ 3 * 1 = 3 via triple_two_completions_unique!
        have b_d1 : sumTriples N d1Part ≤ 3 := by
          dsimp only [d1Part]
          rw [sumTriples_add_fn, sumTriples_add_fn]
          have u1 := sumTriples_bInt_unique (N := N) (P := fun x y z => is4APTripleWith x y z i = true ∧ is4APTripleWith x y z a = true)
            (fun x1 y1 z1 x2 y2 z2 hxy1 hyz1 _ hxy2 hyz2 _ h1 h2 =>
              triple_two_completions_unique hni.1 hxy1 hyz1 hxy2 hyz2 h1.1 h1.2 h2.1 h2.2)
          have u2 := sumTriples_bInt_unique (N := N) (P := fun x y z => is4APTripleWith x y z i = true ∧ is4APTripleWith x y z b = true)
            (fun x1 y1 z1 x2 y2 z2 hxy1 hyz1 _ hxy2 hyz2 _ h1 h2 =>
              triple_two_completions_unique hni.2.1 hxy1 hyz1 hxy2 hyz2 h1.1 h1.2 h2.1 h2.2)
          have u3 := sumTriples_bInt_unique (N := N) (P := fun x y z => is4APTripleWith x y z i = true ∧ is4APTripleWith x y z c = true)
            (fun x1 y1 z1 x2 y2 z2 hxy1 hyz1 _ hxy2 hyz2 _ h1 h2 =>
              triple_two_completions_unique hni.2.2 hxy1 hyz1 hxy2 hyz2 h1.1 h1.2 h2.1 h2.2)
          omega
        omega
      · rw [bInt_neg hi, Int.zero_mul, Int.mul_zero]; exact Int.le_refl 0
    have hr := sumRange_le hinner
    rw [sumRange_mul_left] at hr
    have h2 := sumRange_is4APTripleWith_le_2 (N := N) hab hbc
    omega
  -- Combine hmixed (≤ 216) and hcc_rest (≤ 140) -> ≤ 356!
  have hcomb : ∀ x y z, x < y → y < z → z < N →
      (if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
          !(has4APList (unionRow3 (.three a b c) (.three x y z))) then
        mixedCompSum N a b c x y z
      else commonComp N a b c x y z) ≤
      (if (unionRow3 (.three a b c) (.three x y z)).length == 6 then mixedCompSum N a b c x y z else 0) +
      (if (unionRow3 (.three a b c) (.three x y z)).length == 6 &&
          !(has4APList (unionRow3 (.three a b c) (.three x y z))) then 0
       else commonComp N a b c x y z) := by
    intro x y z _ _ _
    have hmnn : 0 ≤ mixedCompSum N a b c x y z := by
      have hc3 : ∀ p1 p2 p3 q1 q2 q3 : Nat, 0 ≤ commonComp3 N p1 p2 p3 q1 q2 q3 := by
        intro p1 p2 p3 q1 q2 q3; unfold commonComp3
        rcases sort3 p1 p2 p3 with ⟨a1, a2, a3⟩; rcases sort3 q1 q2 q3 with ⟨b1, b2, b3⟩
        exact commonComp_nonneg N a1 a2 a3 b1 b2 b3
      unfold mixedCompSum
      have := hc3 a b x c y z; have := hc3 a b y c x z; have := hc3 a b z c x y
      have := hc3 a c x b y z; have := hc3 a c y b x z; have := hc3 a c z b x y
      have := hc3 b c x a y z; have := hc3 b c y a x z; have := hc3 b c z a x y
      omega
    cases h6 : ((unionRow3 (.three a b c) (.three x y z)).length == 6) <;>
    cases h4 : has4APList (unionRow3 (.three a b c) (.three x y z)) <;> simp <;> omega
  have hs := sumTriples_le hcomb
  rw [sumTriples_add_fn] at hs
  omega

/-- Combined universal `(3,3)` row-sum bound: `≤ 10800 + 6144 + 4608 + 356 = 21908` for ALL `N : Nat`! -/
theorem rowSum_33_le_21908 {N a b c : Nat} (hab : a < b) (hbc : b < c) :
    sumTriples N (fun x y z =>
      absInt (deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z)) ≤ 21908 := by
  have hpt : ∀ x y z, x < y → y < z → z < N →
      absInt (deltaW N (.three a b c) (.three x y z) - commonComp N a b c x y z) ≤
      (if (unionRow3 (.three a b c) (.three x y z)).length == 4 then absInt (deltaW N (.three a b c) (.three x y z)) else 0) +
      (if (unionRow3 (.three a b c) (.three x y z)).length == 5 then absInt (deltaW N (.three a b c) (.three x y z)) else 0) +
      (if (unionRow3 (.three a b c) (.three x y z)).length == 6 && has4APList (unionRow3 (.three a b c) (.three x y z)) then absInt (deltaW N (.three a b c) (.three x y z)) else 0) +
      (if (unionRow3 (.three a b c) (.three x y z)).length == 6 && !(has4APList (unionRow3 (.three a b c) (.three x y z))) then
        mixedCompSum N a b c x y z else commonComp N a b c x y z) := by
    intro x y z hxy hyz _
    have hlen_le : (unionRow3 (.three a b c) (.three x y z)).length ≤ 6 := by
      have h := length_unionSorted_add_inter [a, b, c] [x, y, z] ⟨hab, hbc, trivial⟩ ⟨hxy, hyz, trivial⟩
      simp only [List.length_cons, List.length_nil] at h
      dsimp only [unionRow3, Row3.toList]; omega
    have hcc_nn := commonComp_nonneg N a b c x y z
    have hdw_nn := absInt_nonneg (deltaW N (.three a b c) (.three x y z))
    have htri := absInt_sub_le (deltaW N (.three a b c) (.three x y z)) (commonComp N a b c x y z)
    rw [absInt_of_nonneg hcc_nn] at htri
    by_cases h4 : (unionRow3 (.three a b c) (.three x y z)).length = 4
    · simp [h4]; omega
    · by_cases h5 : (unionRow3 (.three a b c) (.three x y z)).length = 5
      · simp [h5]; omega
      · by_cases h6 : (unionRow3 (.three a b c) (.three x y z)).length = 6
        · cases hh : has4APList (unionRow3 (.three a b c) (.three x y z))
          · -- 4-AP-free 6-set: deltaW = c6Count, so deltaW - commonComp = mixedCompSum ≥ 0!
            have heq := deltaW_len6_no4ap_eq_c6 (N := N) hab hbc hxy hyz h6 hh
            have hmc := c6Count_sub_commonComp_eq_mixed (N := N) hab hbc hxy hyz h6
            have hmnn : 0 ≤ mixedCompSum N a b c x y z := by
              have hc3 : ∀ p1 p2 p3 q1 q2 q3 : Nat, 0 ≤ commonComp3 N p1 p2 p3 q1 q2 q3 := by
                intro p1 p2 p3 q1 q2 q3; unfold commonComp3
                rcases sort3 p1 p2 p3 with ⟨a1, a2, a3⟩; rcases sort3 q1 q2 q3 with ⟨b1, b2, b3⟩
                exact commonComp_nonneg N a1 a2 a3 b1 b2 b3
              unfold mixedCompSum
              have := hc3 a b x c y z; have := hc3 a b y c x z; have := hc3 a b z c x y
              have := hc3 a c x b y z; have := hc3 a c y b x z; have := hc3 a c z b x y
              have := hc3 b c x a y z; have := hc3 b c y a x z; have := hc3 b c z a x y
              omega
            rw [heq, hmc, absInt_of_nonneg hmnn]; simp [h6]
          · simp [h6]; omega
        · -- length ≤ 3: deltaW = 0!
          have hz : deltaW N (.three a b c) (.three x y z) = 0 := by
            unfold deltaW
            exact chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => fPert_len_le_3 N (by omega))
          rw [hz, Int.zero_sub, absInt_neg, absInt_of_nonneg hcc_nn]
          simp [h4, h5, h6]
  have hs := sumTriples_le hpt
  rw [sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn] at hs
  have b1 := rowSum_33_ov2_le_10800 (N := N) hab hbc
  have b2 := rowSum_33_ov1_le_6144 (N := N) hab hbc
  have b3 := rowSum_33_ov0_4ap_le_4608 (N := N) hab hbc
  have b4 := rowSum_33_q1c6_le_356 (N := N) hab hbc
  omega

end Lasserre3H4
