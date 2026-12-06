/-
  Lasserre3H4Basis.lean — Order-3 Lasserre (Degree-6 Sum-of-Squares) Formalization
  and Exact Integer Centered-Basis Factorization for the 4-AP Hypergraph H_4(N).

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.

  Defines:
    * Literal non-symmetric Order-3 Lasserre / Degree-6 SoS feasibility `FeasibleL3H4 N D μ`
      on the 4-AP hypergraph H_4(N) (rows of cardinality ≤ 3: `Row3`).
    * Soundness theorem `indicator_feasibleL3H4`: every genuine 4-AP-free subset A ⊆ [0, N)
      induces a feasible Order-3 moment vector of objective |A|.
    * Exact integer witness `muL3H4 N` with D = 8 * 17^6 = 193,100,552 and objective N * D / 17.
    * Universal centered-basis factorization (`sumSub_chiEval`, `sumSub_bernEval`) proving
      the exact integer identity `quadL3_muL3H4_eq_centered` for ALL N : Nat and ALL v : Row3 → Int.
-/

set_option autoImplicit false

namespace Lasserre3H4

/-! ## Section 1: Finite Sums over `[0, N)`, Pairs, Triples, and Order-3 Rows -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def sumPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange N (fun b => sumRange b (fun a => f a b))

def sumTriples (N : Nat) (f : Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => f a b c)))

inductive Row3 where
  | empty : Row3
  | one   : Nat → Row3
  | two   : Nat → Nat → Row3
  | three : Nat → Nat → Nat → Row3
  deriving DecidableEq, Repr

def Row3.valid (N : Nat) : Row3 → Prop
  | .empty => True
  | .one i => i < N
  | .two a b => a < b ∧ b < N
  | .three a b c => a < b ∧ b < c ∧ c < N

def Row3.card : Row3 → Nat
  | .empty => 0
  | .one _ => 1
  | .two _ _ => 2
  | .three _ _ _ => 3

def Row3.toList : Row3 → List Nat
  | .empty => []
  | .one i => [i]
  | .two a b => [a, b]
  | .three a b c => [a, b, c]

def Row3.mem (x : Nat) : Row3 → Bool
  | .empty => false
  | .one i => x == i
  | .two a b => x == a || x == b
  | .three a b c => x == a || x == b || x == c

def Row3.sub (I K : Row3) : Bool :=
  match I with
  | .empty => true
  | .one i => K.mem i
  | .two a b => K.mem a && K.mem b
  | .three a b c => K.mem a && K.mem b && K.mem c

def sumRows3 (N : Nat) (f : Row3 → Int) : Int :=
  f .empty
  + sumRange N (fun i => f (.one i))
  + sumPairs N (fun a b => f (.two a b))
  + sumTriples N (fun a b c => f (.three a b c))

def bInt (P : Prop) [Decidable P] : Int := if P then 1 else 0

theorem bInt_pos {P : Prop} [Decidable P] (h : P) : bInt P = 1 := by simp [bInt, h]
theorem bInt_neg {P : Prop} [Decidable P] (h : ¬ P) : bInt P = 0 := by simp [bInt, h]
theorem bInt_nonneg (P : Prop) [Decidable P] : 0 ≤ bInt P := by by_cases h : P <;> simp [bInt, h]

theorem ite_eq_left {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

theorem ite_eq_right {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    omega

theorem sumRange_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_eq_zero {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → f i = 0) :
    sumRange N f = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem sumRange_add_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_sub_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i - g i) = sumRange N f - sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumRange N (fun i => c * f i) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (N : Nat) (f : Nat → Int) (c : Int) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Int.add_mul]

theorem sumRange_nonneg {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ sumRange N f := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRange_le {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRange_const (N : Nat) (c : Int) : sumRange N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    have hn : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hn, Int.add_mul, Int.one_mul]

theorem sumRange_swap (M N : Nat) (f : Nat → Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
    sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumRange]
    exact (sumRange_eq_zero (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [sumRange, ih, ← sumRange_add_fn]

theorem sumRange_single {N k : Nat} (hk : k < N) (f : Nat → Int) :
    sumRange N (fun i => if i = k then f i else 0) = f k := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases hkn : k = n
    · subst hkn
      have hz : sumRange k (fun i => if i = k then f i else 0) = 0 :=
        sumRange_eq_zero (fun i hi => by rw [ite_eq_right (by omega)])
      rw [hz, ite_eq_left rfl]; omega
    · have hlt : k < n := by omega
      rw [ih hlt, ite_eq_right (by omega)]; omega

theorem sumRange_bInt_unique {N : Nat} {P : Nat → Prop} [DecidablePred P]
    (hu : ∀ i j, i < N → j < N → P i → P j → i = j) :
    sumRange N (fun i => bInt (P i)) ≤ 1 := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    by_cases hn : P n
    · have hz : sumRange n (fun i => bInt (P i)) = 0 :=
        sumRange_eq_zero (fun i hi => bInt_neg (fun hpi => by
          have := hu i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) hpi hn; omega))
      rw [hz, bInt_pos hn]; omega
    · rw [bInt_neg hn]
      have := ih (fun i j hi hj => hu i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
      omega

theorem sumPairs_congr {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = g a b) :
    sumPairs N f = sumPairs N g :=
  sumRange_congr (fun b hb => sumRange_congr (fun a ha => h a b ha hb))

theorem sumPairs_eq_zero {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = 0) : sumPairs N f = 0 :=
  sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h a b ha hb))

theorem sumPairs_add_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b + g a b) = sumPairs N f + sumPairs N g := by
  dsimp only [sumPairs]
  rw [← sumRange_add_fn]
  exact sumRange_congr (fun b _ => sumRange_add_fn b _ _)

theorem sumPairs_sub_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b - g a b) = sumPairs N f - sumPairs N g := by
  dsimp only [sumPairs]
  rw [← sumRange_sub_fn]
  exact sumRange_congr (fun b _ => sumRange_sub_fn b _ _)

theorem sumPairs_mul_left (N : Nat) (c : Int) (f : Nat → Nat → Int) :
    sumPairs N (fun a b => c * f a b) = c * sumPairs N f := by
  dsimp only [sumPairs]
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun b _ => sumRange_mul_left b c _)

theorem sumPairs_mul_right (N : Nat) (f : Nat → Nat → Int) (c : Int) :
    sumPairs N (fun a b => f a b * c) = sumPairs N f * c := by
  dsimp only [sumPairs]
  rw [← sumRange_mul_right]
  exact sumRange_congr (fun b _ => sumRange_mul_right b _ c)

theorem sumPairs_nonneg {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → 0 ≤ f a b) : 0 ≤ sumPairs N f :=
  sumRange_nonneg (fun b hb => sumRange_nonneg (fun a ha => h a b ha hb))

theorem sumPairs_le {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b ≤ g a b) : sumPairs N f ≤ sumPairs N g :=
  sumRange_le (fun b hb => sumRange_le (fun a ha => h a b ha hb))

theorem sumPairs_swap_sumRange (M N : Nat) (f : Nat → Nat → Nat → Int) :
    sumPairs N (fun a b => sumRange M (fun i => f a b i)) =
    sumRange M (fun i => sumPairs N (fun a b => f a b i)) := by
  dsimp only [sumPairs]
  rw [← sumRange_swap]
  exact sumRange_congr (fun b _ => sumRange_swap b M (fun a i => f a b i))

theorem sumPairs_swap_sumPairs (N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumPairs N (fun a b => sumPairs N (fun c d => f a b c d)) =
    sumPairs N (fun c d => sumPairs N (fun a b => f a b c d)) := by
  dsimp only [sumPairs]
  have h1 : ∀ b, b < N →
      sumRange b (fun a => sumRange N (fun d => sumRange d (fun c => f a b c d))) =
      sumRange N (fun d => sumRange d (fun c => sumRange b (fun a => f a b c d))) := by
    intro b _
    rw [sumRange_swap]
    exact sumRange_congr (fun d _ => sumRange_swap b d (fun a c => f a b c d))
  rw [sumRange_congr h1, sumRange_swap]
  exact sumRange_congr (fun d _ => sumRange_swap N d (fun b c => sumRange b (fun a => f a b c d)))

theorem sumPairs_single {N p q : Nat} (hpq : p < q) (hq : q < N) (f : Nat → Nat → Int) :
    sumPairs N (fun a b => if a = p ∧ b = q then f a b else 0) = f p q := by
  dsimp only [sumPairs]
  have h1 : ∀ b, b < N →
      sumRange b (fun a => if a = p ∧ b = q then f a b else 0) =
      if b = q then f p q else 0 := by
    intro b _
    by_cases hbq : b = q
    · subst hbq
      have h2 : ∀ a, a < b → (if a = p ∧ b = b then f a b else 0) = (if a = p then f a b else 0) :=
        fun a _ => by by_cases hap : a = p <;> simp [hap]
      rw [sumRange_congr h2, sumRange_single hpq, ite_eq_left rfl]
    · rw [ite_eq_right hbq]
      exact sumRange_eq_zero (fun a _ => ite_eq_right (fun h => hbq h.2))
  rw [sumRange_congr h1, sumRange_single hq]

theorem sumPairs_bInt_unique {N : Nat} {P : Nat → Nat → Prop} [DecidableRel P]
    (hu : ∀ a1 b1 a2 b2, a1 < b1 → b1 < N → a2 < b2 → b2 < N →
      P a1 b1 → P a2 b2 → a1 = a2 ∧ b1 = b2) :
    sumPairs N (fun a b => bInt (P a b)) ≤ 1 := by
  dsimp only [sumPairs]
  have hrow : ∀ b, b < N → sumRange b (fun a => bInt (P a b)) ≤ bInt (∃ a, a < b ∧ P a b) := by
    intro b hb
    by_cases hex : ∃ a, a < b ∧ P a b
    · rw [bInt_pos hex]
      exact sumRange_bInt_unique (fun a1 a2 h1 h2 hp1 hp2 => (hu a1 b a2 b h1 hb h2 hb hp1 hp2).1)
    · rw [bInt_neg hex]
      have hz : sumRange b (fun a => bInt (P a b)) = 0 :=
        sumRange_eq_zero (fun a ha => bInt_neg (fun hp => hex ⟨a, ha, hp⟩))
      omega
  have hle := sumRange_le hrow
  have hcol : sumRange N (fun b => bInt (∃ a, a < b ∧ P a b)) ≤ 1 :=
    sumRange_bInt_unique (fun b1 b2 hb1 hb2 ⟨a1, ha1, hp1⟩ ⟨a2, ha2, hp2⟩ =>
      (hu a1 b1 a2 b2 ha1 hb1 ha2 hb2 hp1 hp2).2)
  exact Int.le_trans hle hcol

theorem sumTriples_congr {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c = g a b c) :
    sumTriples N f = sumTriples N g :=
  sumRange_congr (fun c hc => sumRange_congr (fun b hb => sumRange_congr (fun a ha => h a b c ha hb hc)))

theorem sumTriples_eq_zero {N : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c = 0) : sumTriples N f = 0 :=
  sumRange_eq_zero (fun c hc => sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h a b c ha hb hc)))

theorem sumTriples_add_fn (N : Nat) (f g : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => f a b c + g a b c) = sumTriples N f + sumTriples N g := by
  dsimp only [sumTriples]
  rw [← sumRange_add_fn]
  apply sumRange_congr; intro c _
  rw [← sumRange_add_fn]
  exact sumRange_congr (fun b _ => sumRange_add_fn b _ _)

theorem sumTriples_sub_fn (N : Nat) (f g : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => f a b c - g a b c) = sumTriples N f - sumTriples N g := by
  dsimp only [sumTriples]
  rw [← sumRange_sub_fn]
  apply sumRange_congr; intro c _
  rw [← sumRange_sub_fn]
  exact sumRange_congr (fun b _ => sumRange_sub_fn b _ _)

theorem sumTriples_mul_left (N : Nat) (k : Int) (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => k * f a b c) = k * sumTriples N f := by
  dsimp only [sumTriples]
  rw [← sumRange_mul_left]
  apply sumRange_congr; intro c _
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun b _ => sumRange_mul_left b k _)

theorem sumTriples_mul_right (N : Nat) (f : Nat → Nat → Nat → Int) (k : Int) :
    sumTriples N (fun a b c => f a b c * k) = sumTriples N f * k := by
  dsimp only [sumTriples]
  rw [← sumRange_mul_right]
  apply sumRange_congr; intro c _
  rw [← sumRange_mul_right]
  exact sumRange_congr (fun b _ => sumRange_mul_right b _ k)

theorem sumTriples_nonneg {N : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → 0 ≤ f a b c) : 0 ≤ sumTriples N f :=
  sumRange_nonneg (fun c hc => sumRange_nonneg (fun b hb => sumRange_nonneg (fun a ha => h a b c ha hb hc)))

theorem sumTriples_le {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c ≤ g a b c) : sumTriples N f ≤ sumTriples N g :=
  sumRange_le (fun c hc => sumRange_le (fun b hb => sumRange_le (fun a ha => h a b c ha hb hc)))

theorem sumTriples_swap_sumRange (M N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => sumRange M (fun i => f a b c i)) =
    sumRange M (fun i => sumTriples N (fun a b c => f a b c i)) := by
  dsimp only [sumTriples]
  rw [← sumRange_swap]
  apply sumRange_congr; intro c _
  rw [← sumRange_swap]
  exact sumRange_congr (fun b _ => sumRange_swap b M (fun a i => f a b c i))

theorem sumTriples_swap_sumPairs (N : Nat) (f : Nat → Nat → Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => sumPairs N (fun u v => f a b c u v)) =
    sumPairs N (fun u v => sumTriples N (fun a b c => f a b c u v)) := by
  dsimp only [sumPairs]
  rw [sumTriples_swap_sumRange]
  apply sumRange_congr; intro v _
  exact sumTriples_swap_sumRange v N (fun a b c u => f a b c u v)

theorem sumTriples_swap_sumTriples (N : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => sumTriples N (fun x y z => f a b c x y z)) =
    sumTriples N (fun x y z => sumTriples N (fun a b c => f a b c x y z)) := by
  have h1 : sumTriples N (fun a b c => sumTriples N (fun x y z => f a b c x y z)) =
      sumTriples N (fun a b c => sumRange N (fun z => sumRange z (fun y => sumRange y (fun x => f a b c x y z)))) := rfl
  rw [h1, sumTriples_swap_sumRange]
  apply sumRange_congr; intro z _
  rw [sumTriples_swap_sumRange]
  apply sumRange_congr; intro y _
  exact sumTriples_swap_sumRange y N (fun a b c x => f a b c x y z)

theorem sumTriples_single {N p q r : Nat} (hpq : p < q) (hqr : q < r) (hr : r < N)
    (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => if a = p ∧ b = q ∧ c = r then f a b c else 0) = f p q r := by
  dsimp only [sumTriples]
  have h1 : ∀ c, c < N →
      sumRange c (fun b => sumRange b (fun a => if a = p ∧ b = q ∧ c = r then f a b c else 0)) =
      if c = r then f p q r else 0 := by
    intro c _
    by_cases hcr : c = r
    · subst hcr
      have h2 : ∀ b, b < c →
          sumRange b (fun a => if a = p ∧ b = q ∧ c = c then f a b c else 0) =
          if b = q then f p q c else 0 := by
        intro b _
        by_cases hbq : b = q
        · subst hbq
          have h3 : ∀ a, a < b →
              (if a = p ∧ b = b ∧ c = c then f a b c else 0) = (if a = p then f a b c else 0) :=
            fun a _ => by by_cases hap : a = p <;> simp [hap]
          rw [sumRange_congr h3, sumRange_single hpq, ite_eq_left rfl]
        · rw [ite_eq_right hbq]
          exact sumRange_eq_zero (fun a _ => ite_eq_right (fun h => hbq h.2.1))
      rw [sumRange_congr h2, sumRange_single hqr, ite_eq_left rfl]
    · rw [ite_eq_right hcr]
      exact sumRange_eq_zero (fun b _ => sumRange_eq_zero (fun a _ => ite_eq_right (fun h => hcr h.2.2)))
  rw [sumRange_congr h1, sumRange_single hr]

theorem sumTriples_bInt_unique {N : Nat} {P : Nat → Nat → Nat → Prop}
    [∀ a b c, Decidable (P a b c)]
    (hu : ∀ a1 b1 c1 a2 b2 c2,
      a1 < b1 → b1 < c1 → c1 < N → a2 < b2 → b2 < c2 → c2 < N →
      P a1 b1 c1 → P a2 b2 c2 → a1 = a2 ∧ b1 = b2 ∧ c1 = c2) :
    sumTriples N (fun a b c => bInt (P a b c)) ≤ 1 := by
  dsimp only [sumTriples]
  have h1 : ∀ c, c < N →
      sumRange c (fun b => sumRange b (fun a => bInt (P a b c))) ≤
      bInt (∃ b, b < c ∧ ∃ a, a < b ∧ P a b c) := by
    intro c hc
    by_cases hex : ∃ b, b < c ∧ ∃ a, a < b ∧ P a b c
    · rw [bInt_pos hex]
      exact sumPairs_bInt_unique (fun a1 b1 a2 b2 h1 h2 h3 h4 hp1 hp2 => by
        have h := hu a1 b1 c a2 b2 c h1 h2 hc h3 h4 hc hp1 hp2
        exact ⟨h.1, h.2.1⟩)
    · rw [bInt_neg hex]
      have hz : sumRange c (fun b => sumRange b (fun a => bInt (P a b c))) = 0 :=
        sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha =>
          bInt_neg (fun hp => hex ⟨b, hb, a, ha, hp⟩)))
      omega
  have hle := sumRange_le h1
  have hcol : sumRange N (fun c => bInt (∃ b, b < c ∧ ∃ a, a < b ∧ P a b c)) ≤ 1 :=
    sumRange_bInt_unique (fun c1 c2 hc1 hc2 ⟨b1, hb1, a1, ha1, hp1⟩ ⟨b2, hb2, a2, ha2, hp2⟩ =>
      (hu a1 b1 c1 a2 b2 c2 ha1 hb1 hc1 ha2 hb2 hc2 hp1 hp2).2.2)
  exact Int.le_trans hle hcol

theorem sumRows3_congr {N : Nat} {f g : Row3 → Int} (h : ∀ I, I.valid N → f I = g I) :
    sumRows3 N f = sumRows3 N g := by
  dsimp only [sumRows3]
  rw [h .empty trivial,
      sumRange_congr (fun i hi => h (.one i) hi),
      sumPairs_congr (fun a b hab hb => h (.two a b) ⟨hab, hb⟩),
      sumTriples_congr (fun a b c hab hbc hc => h (.three a b c) ⟨hab, hbc, hc⟩)]

theorem sumRows3_add_fn (N : Nat) (f g : Row3 → Int) :
    sumRows3 N (fun I => f I + g I) = sumRows3 N f + sumRows3 N g := by
  dsimp only [sumRows3]
  rw [sumRange_add_fn, sumPairs_add_fn, sumTriples_add_fn]; omega

theorem sumRows3_mul_left (N : Nat) (c : Int) (f : Row3 → Int) :
    sumRows3 N (fun I => c * f I) = c * sumRows3 N f := by
  dsimp only [sumRows3]
  rw [sumRange_mul_left, sumPairs_mul_left, sumTriples_mul_left]
  rw [Int.mul_add, Int.mul_add, Int.mul_add]

theorem sumRows3_mul_right (N : Nat) (f : Row3 → Int) (c : Int) :
    sumRows3 N (fun I => f I * c) = sumRows3 N f * c := by
  dsimp only [sumRows3]
  rw [sumRange_mul_right, sumPairs_mul_right, sumTriples_mul_right]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]

theorem sumRows3_swap_sumRange (M N : Nat) (f : Row3 → Nat → Int) :
    sumRows3 N (fun I => sumRange M (fun i => f I i)) =
    sumRange M (fun i => sumRows3 N (fun I => f I i)) := by
  dsimp only [sumRows3]
  rw [sumRange_swap N M, sumPairs_swap_sumRange, sumTriples_swap_sumRange,
      ← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]

theorem sumRows3_swap_sumPairs (N : Nat) (f : Row3 → Nat → Nat → Int) :
    sumRows3 N (fun I => sumPairs N (fun a b => f I a b)) =
    sumPairs N (fun a b => sumRows3 N (fun I => f I a b)) := by
  dsimp only [sumPairs]
  rw [sumRows3_swap_sumRange]
  apply sumRange_congr; intro b _
  exact sumRows3_swap_sumRange b N (fun I a => f I a b)

theorem sumRows3_swap_sumTriples (N : Nat) (f : Row3 → Nat → Nat → Nat → Int) :
    sumRows3 N (fun I => sumTriples N (fun a b c => f I a b c)) =
    sumTriples N (fun a b c => sumRows3 N (fun I => f I a b c)) := by
  dsimp only [sumTriples]
  rw [sumRows3_swap_sumRange]
  apply sumRange_congr; intro c _
  rw [sumRows3_swap_sumRange]
  apply sumRange_congr; intro b _
  exact sumRows3_swap_sumRange b N (fun I a => f I a b c)

theorem sumRows3_swap_sumRows3 (N : Nat) (f : Row3 → Row3 → Int) :
    sumRows3 N (fun I => sumRows3 N (fun J => f I J)) =
    sumRows3 N (fun J => sumRows3 N (fun I => f I J)) := by
  have h1 : sumRows3 N (fun I => sumRows3 N (fun J => f I J)) =
      sumRows3 N (fun I => f I .empty + sumRange N (fun j => f I (.one j))
        + sumPairs N (fun c d => f I (.two c d)) + sumTriples N (fun x y z => f I (.three x y z))) := rfl
  rw [h1, sumRows3_add_fn, sumRows3_add_fn, sumRows3_add_fn]
  rw [sumRows3_swap_sumRange, sumRows3_swap_sumPairs, sumRows3_swap_sumTriples]
  rfl

theorem sumRows3_mul_sumRows3 (N : Nat) (a b : Row3 → Int) :
    sumRows3 N (fun I => sumRows3 N (fun J => a I * b J)) =
    (sumRows3 N a) * (sumRows3 N b) := by
  have h1 : ∀ I, I.valid N → sumRows3 N (fun J => a I * b J) = a I * sumRows3 N b :=
    fun I _ => sumRows3_mul_left N (a I) b
  rw [sumRows3_congr h1, sumRows3_mul_right]

/-! ## Section 2: Sorted Supports, 4-AP Predicate, and Literal Order-3 Lasserre Feasibility -/

def insSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insSorted x ys

def unionSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => unionSorted xs (insSorted x ys)

def unionRow3 (I J : Row3) : List Nat :=
  unionSorted I.toList J.toList

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Strictly increasing predicate on `List Nat`. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlySorted (y :: rest)

/-- `has4APList U` is true iff `U` contains four elements `a < b < c < d` forming a 4-AP. -/
def has4APAux (full : List Nat) : List Nat → Bool
  | [] => false
  | a :: rest =>
    let rec checkB : List Nat → Bool
      | [] => false
      | b :: bs =>
        if a < b then
          let d := b - a
          if memNat (b + d) full && memNat (b + 2 * d) full then true
          else checkB bs
        else checkB bs
    checkB full || has4APAux full rest

def has4APList (U : List Nat) : Bool := has4APAux U U

theorem memNat_insSorted (x z : Nat) (xs : List Nat) :
    memNat z (insSorted x xs) = ((z == x) || memNat z xs) := by
  induction xs with
  | nil => simp [insSorted, memNat]
  | cons y ys ih =>
    simp only [insSorted]
    by_cases h1 : x < y
    · rw [ite_eq_left h1]; simp [memNat]
    · by_cases h2 : (x == y) = true
      · have hxy : x = y := eq_of_beq h2
        subst hxy
        rw [ite_eq_right h1, ite_eq_left h2]
        simp only [memNat]
        cases (z == x) <;> simp
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp only [memNat, ih]
        cases (z == y) <;> cases (z == x) <;> simp

theorem memNat_unionSorted (z : Nat) (xs ys : List Nat) :
    memNat z (unionSorted xs ys) = (memNat z xs || memNat z ys) := by
  induction xs generalizing ys with
  | nil => simp [unionSorted, memNat]
  | cons x xs ih =>
    simp only [unionSorted, ih, memNat_insSorted, memNat]
    cases (z == x) <;> cases memNat z xs <;> cases memNat z ys <;> rfl

theorem memNat_row3_toList (x : Nat) (I : Row3) :
    memNat x I.toList = I.mem x := by
  cases I <;> simp [Row3.toList, Row3.mem, memNat, Bool.or_assoc]

theorem strictlySorted_head_lt {x y : Nat} {ys : List Nat}
    (hs : StrictlySorted (x :: ys)) (hm : memNat y ys = true) : x < y := by
  induction ys generalizing x with
  | nil => simp [memNat] at hm
  | cons z zs ih =>
    obtain ⟨hxz, hzs⟩ := hs
    simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | hmem
    · exact hxz
    · exact Nat.lt_trans hxz (ih hzs hmem)

theorem strictlySorted_not_mem_tail {x : Nat} {ys : List Nat}
    (hs : StrictlySorted (x :: ys)) : memNat x ys = false := by
  cases h : memNat x ys with
  | false => rfl
  | true =>
    have hlt := strictlySorted_head_lt hs h
    omega

theorem strictlySorted_tail {x : Nat} {ys : List Nat}
    (hs : StrictlySorted (x :: ys)) : StrictlySorted ys := by
  cases ys with
  | nil => trivial
  | cons y rest => exact hs.2

theorem strictlySorted_insSorted (x : Nat) {xs : List Nat} (hs : StrictlySorted xs) :
    StrictlySorted (insSorted x xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    simp only [insSorted]
    by_cases h1 : x < y
    · rw [ite_eq_left h1]; exact ⟨h1, hs⟩
    · by_cases h2 : (x == y) = true
      · rw [ite_eq_right h1, ite_eq_left h2]; exact hs
      · rw [ite_eq_right h1, ite_eq_right h2]
        have hyx : y < x := by
          have hne : x ≠ y := fun h => h2 (beq_iff_eq.mpr h)
          omega
        cases ys with
        | nil => exact ⟨hyx, trivial⟩
        | cons z zs =>
          obtain ⟨hyz, hzs⟩ := hs
          have ih' := ih hzs
          simp only [insSorted] at ih' ⊢
          by_cases h3 : x < z
          · rw [ite_eq_left h3] at ih' ⊢; exact ⟨hyx, ih'⟩
          · by_cases h4 : (x == z) = true
            · rw [ite_eq_right h3, ite_eq_left h4] at ih' ⊢; exact ⟨hyz, ih'⟩
            · rw [ite_eq_right h3, ite_eq_right h4] at ih' ⊢; exact ⟨hyz, ih'⟩

theorem strictlySorted_unionSorted {xs ys : List Nat} (hy : StrictlySorted ys) :
    StrictlySorted (unionSorted xs ys) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih => exact ih (strictlySorted_insSorted x hy)

theorem strictlySorted_row3_toList {N : Nat} {I : Row3} (hI : I.valid N) :
    StrictlySorted I.toList := by
  cases I with
  | empty => trivial
  | one _ => trivial
  | two a b => exact ⟨hI.1, trivial⟩
  | three a b c => exact ⟨hI.1, hI.2.1, trivial⟩

/-- Quadratic form of the Order-3 Lasserre moment matrix `M_3(μ)` on `[0, N)`. -/
def quadL3 (N : Nat) (μ : List Nat → Int) (v : Row3 → Int) : Int :=
  sumRows3 N (fun I => sumRows3 N (fun J => v I * v J * μ (unionRow3 I J)))

/-- Literal non-symmetric Order-3 Lasserre / Degree-6 SoS feasibility on the 4-AP hypergraph H_4(N). -/
structure FeasibleL3H4 (N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  D_pos    : 0 < D
  norm_one : μ [] = D
  zero_4ap : ∀ U : List Nat, has4APList U = true → μ U = 0
  nonneg   : ∀ U : List Nat, 0 ≤ μ U
  psd      : ∀ v : Row3 → Int, 0 ≤ quadL3 N μ v

/-! ## Section 3: Soundness (`indicator_feasibleL3H4`) -/

def allIn (A : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => A x && allIn A xs

def muIndicator (A : Nat → Bool) (U : List Nat) : Int :=
  if allIn A U then 1 else 0

theorem allIn_insSorted (A : Nat → Bool) (x : Nat) (xs : List Nat) :
    allIn A (insSorted x xs) = (A x && allIn A xs) := by
  induction xs with
  | nil => simp [insSorted, allIn]
  | cons y ys ih =>
    simp only [insSorted]
    by_cases h1 : x < y
    · rw [ite_eq_left h1]; simp [allIn]
    · by_cases h2 : (x == y) = true
      · have hxy : x = y := eq_of_beq h2
        subst hxy
        rw [ite_eq_right h1, ite_eq_left h2]
        simp only [allIn]
        cases A x <;> simp
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp only [allIn, ih]
        cases A x <;> cases A y <;> simp

theorem allIn_unionSorted (A : Nat → Bool) (xs ys : List Nat) :
    allIn A (unionSorted xs ys) = (allIn A xs && allIn A ys) := by
  induction xs generalizing ys with
  | nil => simp [unionSorted, allIn]
  | cons x xs ih =>
    simp only [unionSorted, ih, allIn_insSorted, allIn]
    cases A x <;> cases allIn A xs <;> cases allIn A ys <;> rfl

theorem allIn_mem (A : Nat → Bool) {U : List Nat} {x : Nat}
    (ha : allIn A U = true) (hm : memNat x U = true) : A x = true := by
  induction U with
  | nil => simp [memNat] at hm
  | cons y ys ih =>
    simp only [allIn, Bool.and_eq_true] at ha
    simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | hm'
    · exact ha.1
    · exact ih ha.2 hm'

theorem has4APList_sound {U : List Nat} (h : has4APList U = true) :
    ∃ a d : Nat, 0 < d ∧
      memNat a U = true ∧ memNat (a + d) U = true ∧
      memNat (a + 2 * d) U = true ∧ memNat (a + 3 * d) U = true := by
  have aux : ∀ xs : List Nat,
      (∀ z, memNat z xs = true → memNat z U = true) →
      has4APAux U xs = true →
      ∃ a d : Nat, 0 < d ∧
        memNat a U = true ∧ memNat (a + d) U = true ∧
        memNat (a + 2 * d) U = true ∧ memNat (a + 3 * d) U = true := by
    intro xs hsub haux
    induction xs with
    | nil => simp [has4APAux] at haux
    | cons a rest ih =>
      simp only [has4APAux, Bool.or_eq_true] at haux
      rcases haux with hchk | hrest
      · have haU : memNat a U = true := hsub a (by simp [memNat])
        have hcb : ∀ ys : List Nat,
            (∀ z, memNat z ys = true → memNat z U = true) →
            has4APAux.checkB U a ys = true →
            ∃ d : Nat, 0 < d ∧
              memNat (a + d) U = true ∧ memNat (a + 2 * d) U = true ∧ memNat (a + 3 * d) U = true := by
          intro ys hys hc
          induction ys with
          | nil => simp [has4APAux.checkB] at hc
          | cons b bs ihb =>
            simp only [has4APAux.checkB] at hc
            split at hc
            · rename_i hab
              split at hc
              · rename_i hboth
                simp only [Bool.and_eq_true] at hboth
                have hbU : memNat b U = true := hys b (by simp [memNat])
                refine ⟨b - a, by omega, ?_, ?_, ?_⟩
                · have : a + (b - a) = b := by omega
                  rw [this]; exact hbU
                · have : a + 2 * (b - a) = b + (b - a) := by omega
                  rw [this]; exact hboth.1
                · have : a + 3 * (b - a) = b + 2 * (b - a) := by omega
                  rw [this]; exact hboth.2
              · exact ihb (fun z hz => hys z (by simp [memNat, hz])) hc
            · exact ihb (fun z hz => hys z (by simp [memNat, hz])) hc
        obtain ⟨d, hd, h1, h2, h3⟩ := hcb U (fun _ hz => hz) hchk
        exact ⟨a, d, hd, haU, h1, h2, h3⟩
      · exact ih (fun z hz => hsub z (by simp [memNat, hz])) hrest
  exact aux U (fun _ hz => hz) h

/-- Soundness of `FeasibleL3H4`: every genuine 4-AP-free subset `A ⊆ [0, N)` yields a feasible
    Order-3 Lasserre moment vector of normalization `D = 1` and objective `|A|`. -/
theorem indicator_feasibleL3H4 (N : Nat) (A : Nat → Bool)
    (h4free : ∀ a d : Nat, 0 < d → ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true ∧ A (a + 3 * d) = true)) :
    FeasibleL3H4 N 1 (muIndicator A) := by
  refine ⟨by omega, rfl, ?_, ?_, ?_⟩
  · intro U h4
    obtain ⟨a, d, hd, h0, h1, h2, h3⟩ := has4APList_sound h4
    unfold muIndicator
    cases hall : allIn A U with
    | false => rfl
    | true =>
      exfalso
      exact h4free a d hd ⟨allIn_mem A hall h0, allIn_mem A hall h1, allIn_mem A hall h2, allIn_mem A hall h3⟩
  · intro U; unfold muIndicator; split <;> omega
  · intro v
    unfold quadL3
    have hmul : ∀ I J : Row3,
        v I * v J * muIndicator A (unionRow3 I J) =
        (v I * muIndicator A I.toList) * (v J * muIndicator A J.toList) := by
      intro I J
      unfold muIndicator unionRow3
      rw [allIn_unionSorted]
      cases allIn A I.toList <;> cases allIn A J.toList <;> simp <;> ac_rfl
    have hcongr : sumRows3 N (fun I => sumRows3 N (fun J => v I * v J * muIndicator A (unionRow3 I J))) =
        sumRows3 N (fun I => sumRows3 N (fun J => (v I * muIndicator A I.toList) * (v J * muIndicator A J.toList))) :=
      sumRows3_congr (fun I _ => sumRows3_congr (fun J _ => hmul I J))
    rw [hcongr, sumRows3_mul_sumRows3]
    exact sq_nonneg _

/-! ## Section 4: Exact Integer Witness `muL3H4 N` (D = 8 * 17^6 = 193,100,552) -/

def pow17 : Nat → Int
  | 0 => 1
  | n + 1 => 17 * pow17 n

def is4AP4 (a b c d : Nat) : Bool :=
  (b - a == c - b) && (c - b == d - c)

/-- Checks whether sorted triple `(x0, x1, x2)` (`x0 < x1 < x2`) plus vertex `i ∉ {x0,x1,x2}`
    forms a 4-AP. Returns `false` automatically if `i ∈ {x0, x1, x2}`. -/
def is4APTripleWith (x0 x1 x2 i : Nat) : Bool :=
  if i < x0 then is4AP4 i x0 x1 x2
  else if i == x0 then false
  else if i < x1 then is4AP4 x0 i x1 x2
  else if i == x1 then false
  else if i < x2 then is4AP4 x0 x1 i x2
  else if i == x2 then false
  else is4AP4 x0 x1 x2 i

/-- Count of vertices `i < N` simultaneously completing BOTH triples `(x0,x1,x2)` and `(y0,y1,y2)` to a 4-AP. -/
def commonComp (N x0 x1 x2 y0 y1 y2 : Nat) : Int :=
  sumRange N (fun i => bInt (is4APTripleWith x0 x1 x2 i = true ∧ is4APTripleWith y0 y1 y2 i = true))

theorem commonComp_nonneg (N x0 x1 x2 y0 y1 y2 : Nat) :
    0 ≤ commonComp N x0 x1 x2 y0 y1 y2 :=
  sumRange_nonneg (fun _ _ => bInt_nonneg _)

theorem commonComp_symm (N x0 x1 x2 y0 y1 y2 : Nat) :
    commonComp N x0 x1 x2 y0 y1 y2 = commonComp N y0 y1 y2 x0 x1 x2 := by
  unfold commonComp
  apply sumRange_congr; intro i _
  by_cases h1 : is4APTripleWith x0 x1 x2 i = true <;>
  by_cases h2 : is4APTripleWith y0 y1 y2 i = true <;>
  simp [bInt, h1, h2]

/-- Exact sum of `commonComp N` over all 10 unordered `(3, 3)` partitions of a sorted 6-element list. -/
def c6Count (N : Nat) : List Nat → Int
  | [u0, u1, u2, u3, u4, u5] =>
      commonComp N u0 u1 u2 u3 u4 u5
    + commonComp N u0 u1 u3 u2 u4 u5
    + commonComp N u0 u1 u4 u2 u3 u5
    + commonComp N u0 u1 u5 u2 u3 u4
    + commonComp N u0 u2 u3 u1 u4 u5
    + commonComp N u0 u2 u4 u1 u3 u5
    + commonComp N u0 u2 u5 u1 u3 u4
    + commonComp N u0 u3 u4 u1 u2 u5
    + commonComp N u0 u3 u5 u1 u2 u4
    + commonComp N u0 u4 u5 u1 u2 u3
  | _ => 0

theorem c6Count_nonneg (N : Nat) (U : List Nat) : 0 ≤ c6Count N U := by
  match U with
  | [u0, u1, u2, u3, u4, u5] =>
    dsimp only [c6Count]
    have h0 := commonComp_nonneg N u0 u1 u2 u3 u4 u5
    have h1 := commonComp_nonneg N u0 u1 u3 u2 u4 u5
    have h2 := commonComp_nonneg N u0 u1 u4 u2 u3 u5
    have h3 := commonComp_nonneg N u0 u1 u5 u2 u3 u4
    have h4 := commonComp_nonneg N u0 u2 u3 u1 u4 u5
    have h5 := commonComp_nonneg N u0 u2 u4 u1 u3 u5
    have h6 := commonComp_nonneg N u0 u2 u5 u1 u3 u4
    have h7 := commonComp_nonneg N u0 u3 u4 u1 u2 u5
    have h8 := commonComp_nonneg N u0 u3 u5 u1 u2 u4
    have h9 := commonComp_nonneg N u0 u4 u5 u1 u2 u3
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact Int.le_refl 0

/-- Exact integer Order-3 pseudomoment vector `muL3H4 N` with `D = 8 * 17^6 = 193,100,552`. -/
def D17 : Int := 8 * pow17 6

def fPert (N : Nat) (U : List Nat) : Int :=
  if has4APList U then -8
  else if U.length == 6 then c6Count N U
  else 0

def muL3H4 (N : Nat) (U : List Nat) : Int :=
  if has4APList U then 0
  else 8 * pow17 (6 - U.length) + (if U.length == 6 then c6Count N U else 0)

theorem muL3H4_eq_bern_plus_pert (N : Nat) (U : List Nat) :
    muL3H4 N U = pow17 (6 - U.length) * (8 + fPert N U) := by
  unfold muL3H4 fPert
  cases h4 : has4APList U with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases h6 : (U.length == 6) = true
    · have heq : U.length = 6 := eq_of_beq h6
      rw [ite_eq_left h6, heq, Nat.sub_self]
      dsimp only [pow17]; omega
    · rw [ite_eq_right h6, Int.add_zero, Int.add_zero, Int.mul_comm]

theorem pow17_pos (k : Nat) : 0 < pow17 k := by
  induction k with
  | zero => decide
  | succ n ih => simp only [pow17]; omega

theorem pow17_add (a b : Nat) : pow17 (a + b) = pow17 a * pow17 b := by
  induction a with
  | zero => simp [pow17]
  | succ n ih => simp only [Nat.succ_add, pow17, ih, Int.mul_assoc]

theorem muL3H4_nonneg (N : Nat) (U : List Nat) : 0 ≤ muL3H4 N U := by
  unfold muL3H4
  cases has4APList U with
  | true => exact Int.le_refl 0
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hp := pow17_pos (6 - U.length)
    have hc := c6Count_nonneg N U
    split <;> omega

theorem muL3H4_empty (N : Nat) : muL3H4 N [] = D17 := rfl

theorem muL3H4_zero_4ap (N : Nat) (U : List Nat) (h : has4APList U = true) :
    muL3H4 N U = 0 := by simp [muL3H4, h]

theorem muL3H4_singleton (N i : Nat) : muL3H4 N [i] = 8 * pow17 5 := by
  unfold muL3H4
  have h4 : has4APList [i] = false := by
    have hlt : ¬ (i < i) := Nat.lt_irrefl i
    simp [has4APList, has4APAux, has4APAux.checkB, hlt]
  rw [h4]; rfl

theorem muL3H4_objective (N : Nat) :
    17 * sumRange N (fun i => muL3H4 N [i]) = (N : Int) * D17 := by
  have hc : sumRange N (fun i => muL3H4 N [i]) = (N : Int) * (8 * pow17 5) := by
    rw [sumRange_congr (fun i _ => muL3H4_singleton N i), sumRange_const]
  rw [hc]
  have hd : D17 = 17 * (8 * pow17 5) := by decide
  rw [hd]; ac_rfl

/-! ## Section 5: Universal Centered-Basis Factorization (`chiEval`, `bernEval`, `sumSub`) -/

/-- Exact centered perturbation evaluation on a sorted list `U` with membership predicates `inI, inJ`. -/
def chiEval (inI inJ : Nat → Bool) (f : List Nat → Int) : List Nat → Int
  | [] => f []
  | hd :: xs =>
    let restTake := chiEval inI inJ (fun S => f (hd :: S)) xs
    let restSkip := chiEval inI inJ f xs
    match inI hd, inJ hd with
    | false, false => restSkip
    | true,  false => restTake - restSkip
    | false, true  => restTake - restSkip
    | true,  true  => 15 * restTake + restSkip

/-- Pure Bernoulli centered diagonal evaluation on a sorted list `U`. -/
def bernEval (inI inJ : Nat → Bool) : List Nat → Int
  | [] => 8
  | hd :: xs =>
    match inI hd, inJ hd with
    | false, false => bernEval inI inJ xs
    | true,  true  => 16 * bernEval inI inJ xs
    | _,     _     => 0

/-- Subset sum over all `p ⊆ inK` supported on `U`. -/
def sumSub (inK : Nat → Bool) : List Nat → ((Nat → Bool) → Int) → Int
  | [], g => g (fun _ => false)
  | hd :: xs, g =>
    if inK hd then
      sumSub inK xs (fun p => g (fun y => if y == hd then true else p y))
      + sumSub inK xs (fun p => g (fun y => if y == hd then false else p y))
    else
      sumSub inK xs (fun p => g (fun y => if y == hd then false else p y))

/-- Filtered list of elements of `U` satisfying `p`. -/
def filterPred (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | hd :: xs => if p hd then hd :: filterPred p xs else filterPred p xs

/-- Count of elements of `U` in both `inK` and `inL`. -/
def countBoth (inK inL : Nat → Bool) : List Nat → Nat
  | [] => 0
  | hd :: xs => (if inK hd && inL hd then 1 else 0) + countBoth inK inL xs

theorem chiEval_congr_pred {inI1 inJ1 inI2 inJ2 : Nat → Bool} {f1 f2 : List Nat → Int} {U : List Nat}
    (hI : ∀ x, memNat x U = true → inI1 x = inI2 x)
    (hJ : ∀ x, memNat x U = true → inJ1 x = inJ2 x)
    (hf : ∀ S, f1 S = f2 S) :
    chiEval inI1 inJ1 f1 U = chiEval inI2 inJ2 f2 U := by
  induction U generalizing f1 f2 with
  | nil => exact hf []
  | cons hd xs ih =>
    simp only [chiEval]
    rw [hI hd (by simp [memNat]), hJ hd (by simp [memNat])]
    have hI' : ∀ z, memNat z xs = true → inI1 z = inI2 z := fun z hz => hI z (by simp [memNat, hz])
    have hJ' : ∀ z, memNat z xs = true → inJ1 z = inJ2 z := fun z hz => hJ z (by simp [memNat, hz])
    rw [ih hI' hJ' (fun S => hf (hd :: S)), ih hI' hJ' hf]

theorem bernEval_congr_pred {inI1 inJ1 inI2 inJ2 : Nat → Bool} {U : List Nat}
    (hI : ∀ x, memNat x U = true → inI1 x = inI2 x)
    (hJ : ∀ x, memNat x U = true → inJ1 x = inJ2 x) :
    bernEval inI1 inJ1 U = bernEval inI2 inJ2 U := by
  induction U with
  | nil => rfl
  | cons hd xs ih =>
    simp only [bernEval]
    rw [hI hd (by simp [memNat]), hJ hd (by simp [memNat]),
        ih (fun z hz => hI z (by simp [memNat, hz])) (fun z hz => hJ z (by simp [memNat, hz]))]

theorem sumSub_congr (inK : Nat → Bool) (U : List Nat) (g1 g2 : (Nat → Bool) → Int)
    (h : ∀ p, g1 p = g2 p) : sumSub inK U g1 = sumSub inK U g2 := by
  induction U generalizing g1 g2 with
  | nil => exact h _
  | cons hd xs ih =>
    simp only [sumSub]
    split
    · rw [ih _ _ (fun p => h _), ih _ _ (fun p => h _)]
    · rw [ih _ _ (fun p => h _)]

theorem sumSub_add (inK : Nat → Bool) (U : List Nat) (g1 g2 : (Nat → Bool) → Int) :
    sumSub inK U (fun p => g1 p + g2 p) = sumSub inK U g1 + sumSub inK U g2 := by
  induction U generalizing g1 g2 with
  | nil => rfl
  | cons hd xs ih =>
    simp only [sumSub]
    split
    · rw [ih, ih]; omega
    · exact ih _ _

theorem sumSub_sub (inK : Nat → Bool) (U : List Nat) (g1 g2 : (Nat → Bool) → Int) :
    sumSub inK U (fun p => g1 p - g2 p) = sumSub inK U g1 - sumSub inK U g2 := by
  induction U generalizing g1 g2 with
  | nil => rfl
  | cons hd xs ih =>
    simp only [sumSub]
    split
    · rw [ih, ih]; omega
    · exact ih _ _

theorem sumSub_mul_left (inK : Nat → Bool) (U : List Nat) (c : Int) (g : (Nat → Bool) → Int) :
    sumSub inK U (fun p => c * g p) = c * sumSub inK U g := by
  induction U generalizing g with
  | nil => rfl
  | cons hd xs ih =>
    simp only [sumSub]
    split
    · rw [ih, ih, Int.mul_add]
    · exact ih _

theorem sumSub_zero (inK : Nat → Bool) (U : List Nat) :
    sumSub inK U (fun _ => 0) = 0 := by
  induction U with
  | nil => rfl
  | cons hd xs ih =>
    simp only [sumSub]
    split
    · rw [ih]; rfl
    · exact ih

private def chiBranch (b1 b2 : Bool) (t s : Int) : Int :=
  match b1, b2 with
  | false, false => s
  | true,  false => t - s
  | false, true  => t - s
  | true,  true  => 15 * t + s

private def bernBranch (b1 b2 : Bool) (v : Int) : Int :=
  match b1, b2 with
  | false, false => v
  | true,  true  => 16 * v
  | _,     _     => 0

/-- Universal centered-basis factorization for `chiEval`! -/
theorem sumSub_chiEval (inK inL : Nat → Bool) (U : List Nat) (hs : StrictlySorted U)
    (f : List Nat → Int) :
    sumSub inK U (fun inI => sumSub inL U (fun inJ => chiEval inI inJ f U)) =
    pow17 (countBoth inK inL U) * f (filterPred (fun z => inK z || inL z) U) := by
  induction U generalizing f with
  | nil =>
    simp [sumSub, chiEval, countBoth, pow17, filterPred]
  | cons hd xs ih =>
    have hnot : memNat hd xs = false := strictlySorted_not_mem_tail hs
    have hst : StrictlySorted xs := strictlySorted_tail hs
    have hupd : ∀ (b1 b2 : Bool) (p q : Nat → Bool) (f' : List Nat → Int),
        chiEval (fun y => if y == hd then b1 else p y) (fun y => if y == hd then b2 else q y) f' xs =
        chiEval p q f' xs := by
      intro b1 b2 p q f'
      apply chiEval_congr_pred
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true =>
            have heq : z = hd := eq_of_beq hzx
            subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true =>
            have heq : z = hd := eq_of_beq hzx
            subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro _; rfl
    have evalPair : ∀ (b1 b2 : Bool),
        sumSub inK xs (fun p => sumSub inL xs (fun q =>
          chiEval (fun y => if y == hd then b1 else p y)
                  (fun y => if y == hd then b2 else q y) f (hd :: xs))) =
        chiBranch b1 b2
          (pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs))
          (pow17 (countBoth inK inL xs) * f (filterPred (fun z => inK z || inL z) xs)) := by
      intro b1 b2
      have hsimp : ∀ p q,
          chiEval (fun y => if y == hd then b1 else p y)
                  (fun y => if y == hd then b2 else q y) f (hd :: xs) =
          chiBranch b1 b2 (chiEval p q (fun S => f (hd :: S)) xs) (chiEval p q f xs) := by
        intro p q
        dsimp only [chiEval, chiBranch]
        simp only [beq_self_eq_true, ite_true]
        rw [hupd b1 b2 p q (fun S => f (hd :: S)), hupd b1 b2 p q f]
      rw [sumSub_congr _ _ _ _ (fun p => sumSub_congr _ _ _ _ (fun q => hsimp p q))]
      cases b1 <;> cases b2 <;> dsimp only [chiBranch]
      · exact ih hst f
      · rw [sumSub_congr _ _ _ _ (fun p => sumSub_sub _ _ _ _), sumSub_sub, ih hst, ih hst]
      · rw [sumSub_congr _ _ _ _ (fun p => sumSub_sub _ _ _ _), sumSub_sub, ih hst, ih hst]
      · rw [sumSub_congr _ _ _ _ (fun p => by rw [sumSub_add, sumSub_mul_left]),
            sumSub_add, sumSub_mul_left, ih hst, ih hst]
    dsimp only [sumSub, countBoth, filterPred]
    by_cases hKx : inK hd = true
    · by_cases hLx : inL hd = true
      · rw [ite_eq_left hKx]
        simp only [hKx, hLx, Bool.and_true, Bool.or_true, ite_true]
        rw [sumSub_add, sumSub_add, evalPair true true, evalPair true false, evalPair false true, evalPair false false]
        dsimp only [chiBranch]
        have h1 : 1 + countBoth inK inL xs = countBoth inK inL xs + 1 := Nat.add_comm 1 _
        rw [h1]; dsimp only [pow17]
        have h2 : 17 * pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs) =
            17 * (pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs)) := by ac_rfl
        rw [h2]; omega
      · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
        rw [ite_eq_left hKx]
        simp only [hKx, hLf, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
        rw [evalPair true false, evalPair false false]
        dsimp only [chiBranch]; omega
    · have hKf : inK hd = false := Bool.eq_false_iff.mpr hKx
      by_cases hLx : inL hd = true
      · rw [ite_eq_right hKx]
        simp only [hKf, hLx, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
        rw [sumSub_add, evalPair false true, evalPair false false]
        dsimp only [chiBranch]; omega
      · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
        rw [ite_eq_right hKx]
        simp only [hKf, hLf, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact evalPair false false

/-- Universal centered-basis factorization for pure Bernoulli `bernEval`! -/
theorem sumSub_bernEval (inK inL : Nat → Bool) (U : List Nat) (hs : StrictlySorted U) :
    sumSub inK U (fun inI => sumSub inL U (fun inJ => bernEval inI inJ U)) =
    8 * pow17 (countBoth inK inL U) := by
  induction U with
  | nil => simp [sumSub, bernEval, countBoth, pow17]
  | cons hd xs ih =>
    have hnot : memNat hd xs = false := strictlySorted_not_mem_tail hs
    have hst : StrictlySorted xs := strictlySorted_tail hs
    have hupd : ∀ (b1 b2 : Bool) (p q : Nat → Bool),
        bernEval (fun y => if y == hd then b1 else p y) (fun y => if y == hd then b2 else q y) xs =
        bernEval p q xs := by
      intro b1 b2 p q
      apply bernEval_congr_pred
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true =>
            have heq : z = hd := eq_of_beq hzx
            subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true =>
            have heq : z = hd := eq_of_beq hzx
            subst heq; rw [hnot] at hz; cases hz
        simp [hne]
    have evalPair : ∀ (b1 b2 : Bool),
        sumSub inK xs (fun p => sumSub inL xs (fun q =>
          bernEval (fun y => if y == hd then b1 else p y)
                   (fun y => if y == hd then b2 else q y) (hd :: xs))) =
        bernBranch b1 b2 (8 * pow17 (countBoth inK inL xs)) := by
      intro b1 b2
      have hsimp : ∀ p q,
          bernEval (fun y => if y == hd then b1 else p y)
                   (fun y => if y == hd then b2 else q y) (hd :: xs) =
          bernBranch b1 b2 (bernEval p q xs) := by
        intro p q
        dsimp only [bernEval, bernBranch]
        simp only [beq_self_eq_true, ite_true]
        rw [hupd b1 b2 p q]
      rw [sumSub_congr _ _ _ _ (fun p => sumSub_congr _ _ _ _ (fun q => hsimp p q))]
      cases b1 <;> cases b2 <;> dsimp only [bernBranch]
      · exact ih hst
      · rw [sumSub_congr _ _ _ _ (fun _ => sumSub_zero _ _), sumSub_zero]
      · rw [sumSub_congr _ _ _ _ (fun _ => sumSub_zero _ _), sumSub_zero]
      · rw [sumSub_congr _ _ _ _ (fun _ => sumSub_mul_left _ _ _ _), sumSub_mul_left, ih hst]
    dsimp only [sumSub, countBoth]
    by_cases hKx : inK hd = true
    · by_cases hLx : inL hd = true
      · rw [ite_eq_left hKx]
        simp only [hKx, hLx, Bool.and_true, ite_true]
        rw [sumSub_add, sumSub_add, evalPair true true, evalPair true false, evalPair false true, evalPair false false]
        dsimp only [bernBranch]
        have h1 : 1 + countBoth inK inL xs = countBoth inK inL xs + 1 := Nat.add_comm 1 _
        rw [h1]; dsimp only [pow17]
        have h2 : 8 * (17 * pow17 (countBoth inK inL xs)) = 17 * (8 * pow17 (countBoth inK inL xs)) := by ac_rfl
        rw [h2]; omega
      · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
        rw [ite_eq_left hKx]
        simp only [hKx, hLf, Bool.and_false, Bool.false_eq_true, ite_false, Nat.zero_add]
        rw [evalPair true false, evalPair false false]
        dsimp only [bernBranch]; omega
    · have hKf : inK hd = false := Bool.eq_false_iff.mpr hKx
      by_cases hLx : inL hd = true
      · rw [ite_eq_right hKx]
        simp only [hKf, hLx, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]
        rw [sumSub_add, evalPair false true, evalPair false false]
        dsimp only [bernBranch]; omega
      · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
        rw [ite_eq_right hKx]
        simp only [hKf, hLf, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact evalPair false false

/-! ## Section 6: Connecting `Row3` to `chiEval` / `bernEval` and Exact `quadL3` Identity -/

/-- Exact centered coordinates `W_I = ∑_{K ⊇ I} 17^{3 - |K|} v_K`. -/
def W3 (N : Nat) (v : Row3 → Int) (I : Row3) : Int :=
  sumRows3 N (fun K => if I.sub K then pow17 (3 - K.card) * v K else 0)

/-- Exact integer centered perturbation matrix `deltaW N I J`. -/
def deltaW (N : Nat) (I J : Row3) : Int :=
  chiEval (fun x => I.mem x) (fun x => J.mem x) (fPert N) (unionRow3 I J)

/-- Exact integer Bernoulli centered diagonal `bernDiag I J`. -/
def bernDiag (I J : Row3) : Int :=
  if I = J then
    match I with
    | .empty => 8
    | .one _ => 128
    | .two _ _ => 2048
    | .three _ _ _ => 32768
  else 0

theorem chiEval_skip_extra (inI inJ : Nat → Bool) (f : List Nat → Int) :
    ∀ U : List Nat,
    chiEval inI inJ f U = chiEval inI inJ f (filterPred (fun z => inI z || inJ z) U)
  | [] => rfl
  | hd :: xs => by
    dsimp only [chiEval, filterPred]
    by_cases hI : inI hd = true
    · by_cases hJ : inJ hd = true
      · simp only [hI, hJ, Bool.true_or, ite_true, chiEval]
        rw [chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs, chiEval_skip_extra inI inJ f xs]
      · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
        simp only [hI, hJf, Bool.true_or, ite_true, chiEval]
        rw [chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs, chiEval_skip_extra inI inJ f xs]
    · have hIf : inI hd = false := Bool.eq_false_iff.mpr hI
      by_cases hJ : inJ hd = true
      · simp only [hIf, hJ, Bool.false_or, ite_true, chiEval]
        rw [chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs, chiEval_skip_extra inI inJ f xs]
      · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
        simp only [hIf, hJf, Bool.false_or, Bool.false_eq_true, ite_false]
        exact chiEval_skip_extra inI inJ f xs

theorem bernEval_skip_extra (inI inJ : Nat → Bool) :
    ∀ U : List Nat,
    bernEval inI inJ U = bernEval inI inJ (filterPred (fun z => inI z || inJ z) U)
  | [] => rfl
  | hd :: xs => by
    dsimp only [bernEval, filterPred]
    by_cases hI : inI hd = true
    · by_cases hJ : inJ hd = true
      · simp only [hI, hJ, Bool.true_or, ite_true, bernEval]
        rw [bernEval_skip_extra inI inJ xs]
      · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
        simp only [hI, hJf, Bool.true_or, ite_true, bernEval]
    · have hIf : inI hd = false := Bool.eq_false_iff.mpr hI
      by_cases hJ : inJ hd = true
      · simp only [hIf, hJ, Bool.false_or, ite_true, bernEval]
      · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
        simp only [hIf, hJf, Bool.false_or, Bool.false_eq_true, ite_false]
        exact bernEval_skip_extra inI inJ xs

/-- Any two strictly sorted lists with the exact same membership predicate are equal. -/
theorem strictlySorted_ext {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys)
    (hmem : ∀ z, memNat z xs = memNat z ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest =>
      have := hmem y; simp [memNat] at this
  | cons x xr ih =>
    cases ys with
    | nil =>
      have := hmem x; simp [memNat] at this
    | cons y yr =>
      have hxy : x = y := by
        have h1 : memNat x (y :: yr) = true := by rw [← hmem x]; simp [memNat]
        have h2 : memNat y (x :: xr) = true := by rw [hmem y]; simp [memNat]
        simp only [memNat, Bool.or_eq_true, beq_iff_eq] at h1 h2
        rcases h1 with rfl | h1'
        · rfl
        · rcases h2 with h2' | h2'
          · exact h2'.symm
          · have l1 := strictlySorted_head_lt hy h1'
            have l2 := strictlySorted_head_lt hx h2'
            omega
      subst hxy
      congr 1
      apply ih (strictlySorted_tail hx) (strictlySorted_tail hy)
      intro z
      by_cases hzx : z = x
      · subst hzx
        rw [strictlySorted_not_mem_tail hx, strictlySorted_not_mem_tail hy]
      · have hz := hmem z
        have hne : (z == x) = false := beq_false_of_ne hzx
        simp only [memNat, hne, Bool.false_or] at hz
        exact hz

theorem memNat_filterPred (p : Nat → Bool) (z : Nat) (U : List Nat) :
    memNat z (filterPred p U) = (p z && memNat z U) := by
  induction U with
  | nil => simp [filterPred, memNat]
  | cons x xs ih =>
    simp only [filterPred, memNat]
    by_cases hzx : z = x
    · subst hzx
      cases hp : p z <;> simp [memNat, ih, hp]
    · have hne : (z == x) = false := beq_false_of_ne hzx
      cases hp : p x <;> simp [memNat, hne, ih]

theorem strictlySorted_filterPred (p : Nat → Bool) {U : List Nat} (hs : StrictlySorted U) :
    StrictlySorted (filterPred p U) := by
  induction U with
  | nil => trivial
  | cons x xs ih =>
    simp only [filterPred]
    have hst := ih (strictlySorted_tail hs)
    cases p x with
    | false => exact hst
    | true =>
      cases hf : filterPred p xs with
      | nil => trivial
      | cons y ys =>
        refine ⟨?_, by rw [← hf]; exact hst⟩
        have hmy : memNat y (filterPred p xs) = true := by rw [hf]; simp [memNat]
        rw [memNat_filterPred, Bool.and_eq_true] at hmy
        exact strictlySorted_head_lt hs hmy.2

/-- Construct a `Row3` from a list of length ≤ 3. -/
def row3OfList : List Nat → Row3
  | [] => .empty
  | [a] => .one a
  | [a, b] => .two a b
  | [a, b, c] => .three a b c
  | _ => .empty

theorem row3OfList_toList {L : List Nat} (hlen : L.length ≤ 3) :
    (row3OfList L).toList = L := by
  match L with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem row3OfList_valid {N : Nat} {L : List Nat}
    (hs : StrictlySorted L) (hlen : L.length ≤ 3)
    (hlt : ∀ x, memNat x L = true → x < N) :
    (row3OfList L).valid N := by
  match L with
  | [] => trivial
  | [a] => exact hlt a (by simp [memNat])
  | [a, b] => exact ⟨hs.1, hlt b (by simp [memNat])⟩
  | [a, b, c] => exact ⟨hs.1, hs.2.1, hlt c (by simp [memNat])⟩
  | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem filterPred_sub_length {p q : Nat → Bool} (U : List Nat)
    (h : ∀ x, p x = true → q x = true) :
    (filterPred p U).length ≤ (filterPred q U).length := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [filterPred]
    cases hp : p x with
    | false =>
      cases q x <;> simp <;> omega
    | true =>
      rw [h x hp]; simp; omega

theorem length_unionSorted_add_inter (K L : List Nat)
    (hK : StrictlySorted K) (hL : StrictlySorted L) :
    (unionSorted K L).length + countBoth (fun x => memNat x K) (fun x => memNat x L) (unionSorted K L) =
    K.length + L.length := by
  let U := unionSorted K L
  have hU : StrictlySorted U := strictlySorted_unionSorted hL
  have hKeq : filterPred (fun x => memNat x K) U = K := by
    apply strictlySorted_ext (strictlySorted_filterPred _ hU) hK
    intro z
    rw [memNat_filterPred, memNat_unionSorted]
    cases memNat z K <;> simp
  have hLeq : filterPred (fun x => memNat x L) U = L := by
    apply strictlySorted_ext (strictlySorted_filterPred _ hU) hL
    intro z
    rw [memNat_filterPred, memNat_unionSorted]
    cases memNat z L <;> simp
  have hgen : ∀ (p q : Nat → Bool) (V : List Nat),
      (∀ z, memNat z V = true → p z = true ∨ q z = true) →
      V.length + countBoth p q V = (filterPred p V).length + (filterPred q V).length := by
    intro p q V hcov
    induction V with
    | nil => rfl
    | cons x xs ih =>
      have h1 := hcov x (by simp [memNat])
      have h2 := ih (fun z hz => hcov z (by simp [memNat, hz]))
      simp only [List.length_cons, countBoth, filterPred]
      cases hp : p x <;> cases hq : q x
      · rw [hp, hq] at h1; rcases h1 with h | h <;> cases h
      · simp only [Bool.false_and, Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
      · simp only [Bool.and_false, Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
      · simp only [Bool.and_true, ite_true, List.length_cons]; omega
  have hcov : ∀ z, memNat z U = true → memNat z K = true ∨ memNat z L = true := by
    intro z hz
    rw [memNat_unionSorted, Bool.or_eq_true] at hz
    exact hz
  have := hgen (fun x => memNat x K) (fun x => memNat x L) U hcov
  rw [hKeq, hLeq] at this
  exact this

theorem row3_eq_iff_mem {N : Nat} {I J : Row3} (hI : I.valid N) (hJ : J.valid N) :
    I = J ↔ (∀ x, I.mem x = J.mem x) := by
  constructor
  · intro h; subst h; intro _; rfl
  · intro hm
    have hlist : I.toList = J.toList :=
      strictlySorted_ext (strictlySorted_row3_toList hI) (strictlySorted_row3_toList hJ)
        (fun z => by rw [memNat_row3_toList, memNat_row3_toList]; exact hm z)
    cases I <;> cases J <;> simp [Row3.toList] at hlist ⊢ <;> exact hlist

private def allEqOn (I J : Row3) : List Nat → Bool
  | [] => true
  | x :: xs => (I.mem x == J.mem x) && allEqOn I J xs

private theorem allEqOn_true_iff (I J : Row3) (U : List Nat) :
    allEqOn I J U = true ↔ (∀ z, memNat z U = true → I.mem z = J.mem z) := by
  induction U with
  | nil => simp [allEqOn, memNat]
  | cons x xs ih =>
    simp only [allEqOn, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨hx, hxs⟩ z hz
      simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with rfl | hz'
      · exact hx
      · exact hxs z hz'
    · intro h
      exact ⟨h x (by simp [memNat]), fun z hz => h z (by simp [memNat, hz])⟩

theorem bernEval_eq_bernDiag {N : Nat} {I J : Row3} (hI : I.valid N) (hJ : J.valid N) :
    bernEval (fun x => I.mem x) (fun x => J.mem x) (unionRow3 I J) = bernDiag I J := by
  have hU : StrictlySorted (unionRow3 I J) := strictlySorted_unionSorted (strictlySorted_row3_toList hJ)
  have hbe : ∀ U : List Nat,
      bernEval (fun x => I.mem x) (fun x => J.mem x) U =
      if allEqOn I J U then 8 * (16 : Int) ^ (filterPred (fun x => I.mem x) U).length else 0 := by
    intro U
    induction U with
    | nil => simp [bernEval, allEqOn, filterPred]
    | cons x xs ih =>
      simp only [bernEval, allEqOn, filterPred]
      by_cases hIx : I.mem x = true
      · by_cases hJx : J.mem x = true
        · simp only [hIx, hJx, beq_self_eq_true, Bool.true_and, ite_true, ih]
          cases allEqOn I J xs with
          | false => simp
          | true =>
            simp only [ite_true, List.length_cons, Int.pow_succ]
            ac_rfl
        · have hJf : J.mem x = false := Bool.eq_false_iff.mpr hJx
          simp [hIx, hJf]
      · have hIf : I.mem x = false := Bool.eq_false_iff.mpr hIx
        by_cases hJx : J.mem x = true
        · simp [hIf, hJx]
        · have hJf : J.mem x = false := Bool.eq_false_iff.mpr hJx
          simp only [hIf, hJf, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ite_false]
          exact ih
  rw [hbe (unionRow3 I J)]
  have hcond : allEqOn I J (unionRow3 I J) = true ↔ I = J := by
    rw [allEqOn_true_iff, row3_eq_iff_mem hI hJ]
    constructor
    · intro h z
      by_cases hz : memNat z (unionRow3 I J) = true
      · exact h z hz
      · unfold unionRow3 at hz
        rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList] at hz
        cases h1 : I.mem z <;> cases h2 : J.mem z <;> simp [h1, h2] at hz ⊢
    · intro h z _; exact h z
  by_cases hIJ : I = J
  · rw [ite_eq_left (hcond.mpr hIJ)]
    have hfilt : filterPred (fun x => I.mem x) (unionRow3 I J) = I.toList := by
      apply strictlySorted_ext (strictlySorted_filterPred _ hU) (strictlySorted_row3_toList hI)
      intro z
      rw [memNat_filterPred, memNat_row3_toList]
      unfold unionRow3; rw [memNat_unionSorted, memNat_row3_toList]
      cases I.mem z <;> simp
    rw [hfilt, hIJ]
    unfold bernDiag; rw [ite_eq_left rfl]
    cases J <;> simp [Row3.toList]
  · rw [ite_eq_right (fun h => hIJ (hcond.mp h))]
    unfold bernDiag; rw [ite_eq_right hIJ]

theorem sumSub_skip_false (inK : Nat → Bool) (U : List Nat) (hs : StrictlySorted U)
    (g : (Nat → Bool) → Int)
    (hdep : ∀ p q : Nat → Bool, (∀ z, inK z = true → memNat z U = true → p z = q z) → g p = g q) :
    sumSub inK U g = sumSub inK (filterPred inK U) g := by
  induction U generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have hst := strictlySorted_tail hs
    simp only [sumSub, filterPred]
    cases hKx : inK x with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have h1 : sumSub inK xs (fun p => g (fun y => if y == x then false else p y)) =
          sumSub inK xs g := by
        apply sumSub_congr; intro p
        apply hdep
        intro z hKz _
        have hne : (z == x) = false := by
          cases h : (z == x) with
          | false => rfl
          | true =>
            have := eq_of_beq h; subst this; rw [hKx] at hKz; cases hKz
        simp [hne]
      rw [h1]
      exact ih hst g (fun p q h => hdep p q (fun z hKz hz => by
        simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with rfl | hz'
        · rw [hKx] at hKz; cases hKz
        · exact h z hKz hz'))
    | true =>
      simp only [ite_true, sumSub, hKx]
      have h1 := ih hst (fun p => g (fun y => if y == x then true else p y)) (fun p q h =>
        hdep _ _ (fun z hKz hz => by
          simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hz
          rcases hz with rfl | hz'
          · simp
          · by_cases hzx : (z == x) = true
            · simp [hzx]
            · simp [hzx, h z hKz hz']))
      have h2 := ih hst (fun p => g (fun y => if y == x then false else p y)) (fun p q h =>
        hdep _ _ (fun z hKz hz => by
          simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hz
          rcases hz with rfl | hz'
          · simp
          · by_cases hzx : (z == x) = true
            · simp [hzx]
            · simp [hzx, h z hKz hz']))
      rw [h1, h2]

theorem sumSub_congr_supported (inK : Nat → Bool) (U : List Nat) (g1 g2 : (Nat → Bool) → Int)
    (h : ∀ p : Nat → Bool, (∀ z, p z = true → inK z = true ∧ memNat z U = true) → g1 p = g2 p) :
    sumSub inK U g1 = sumSub inK U g2 := by
  induction U generalizing g1 g2 with
  | nil =>
    exact h (fun _ => false) (fun _ hp => by cases hp)
  | cons x xs ih =>
    simp only [sumSub]
    cases hKx : inK x with
    | true =>
      simp only [ite_true]
      rw [ih _ _ (fun p hp => h _ (fun z hz => by
            by_cases hzx : z = x
            · subst hzx; exact ⟨hKx, by simp [memNat]⟩
            · have hne : (z == x) = false := beq_false_of_ne hzx
              simp only [hne, Bool.false_eq_true, ite_false] at hz
              have h1 := hp z hz
              exact ⟨h1.1, by simp [memNat, h1.2]⟩)),
          ih _ _ (fun p hp => h _ (fun z hz => by
            by_cases hzx : z = x
            · subst hzx; simp at hz
            · have hne : (z == x) = false := beq_false_of_ne hzx
              simp only [hne, Bool.false_eq_true, ite_false] at hz
              have h1 := hp z hz
              exact ⟨h1.1, by simp [memNat, h1.2]⟩))]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih _ _ (fun p hp => h _ (fun z hz => by
        by_cases hzx : z = x
        · subst hzx; simp at hz
        · have hne : (z == x) = false := beq_false_of_ne hzx
          simp only [hne, Bool.false_eq_true, ite_false] at hz
          have h1 := hp z hz
          exact ⟨h1.1, by simp [memNat, h1.2]⟩))

theorem sumRows3_sub_eq_sumSub {N : Nat} {K : Row3} (hK : K.valid N)
    (U : List Nat) (hU : StrictlySorted U)
    (hKU : ∀ z, K.mem z = true → memNat z U = true)
    (G : Row3 → Int) :
    sumRows3 N (fun I => if I.sub K then G I else 0) =
    sumSub (fun x => K.mem x) U (fun inI => G (row3OfList (filterPred inI U))) := by
  have hfiltK : filterPred (fun x => K.mem x) U = K.toList := by
    apply strictlySorted_ext (strictlySorted_filterPred _ hU) (strictlySorted_row3_toList hK)
    intro z
    rw [memNat_filterPred, memNat_row3_toList]
    cases hKz : K.mem z with
    | false => simp
    | true => simp [hKU z hKz]
  have hstep : sumSub (fun x => K.mem x) U (fun inI => G (row3OfList (filterPred inI U))) =
      sumSub (fun x => K.mem x) K.toList (fun inI => G (row3OfList (filterPred inI K.toList))) := by
    have hcongr1 : sumSub (fun x => K.mem x) U (fun inI => G (row3OfList (filterPred inI U))) =
        sumSub (fun x => K.mem x) U (fun inI => G (row3OfList (filterPred inI K.toList))) := by
      apply sumSub_congr_supported; intro inI hsup
      congr 2
      apply strictlySorted_ext (strictlySorted_filterPred _ hU)
        (strictlySorted_filterPred _ (strictlySorted_row3_toList hK))
      intro z
      rw [memNat_filterPred, memNat_filterPred, memNat_row3_toList]
      cases hz : inI z with
      | false => simp
      | true =>
        have hs := hsup z hz
        simp [hs.1, hs.2]
    rw [hcongr1]
    rw [sumSub_skip_false (fun x => K.mem x) U hU _ (fun p q h => by
      congr 2
      apply strictlySorted_ext (strictlySorted_filterPred _ (strictlySorted_row3_toList hK))
        (strictlySorted_filterPred _ (strictlySorted_row3_toList hK))
      intro z
      rw [memNat_filterPred, memNat_filterPred, memNat_row3_toList]
      cases hKz : K.mem z with
      | false => simp
      | true => simp [h z hKz (hKU z hKz)])]
    rw [hfiltK]
  rw [hstep]
  cases K with
  | empty =>
    dsimp only [sumRows3]
    have h1 : sumRange N (fun i => if (Row3.one i).sub .empty then G (.one i) else 0) = 0 :=
      sumRange_eq_zero (fun _ _ => rfl)
    have h2 : sumPairs N (fun a b => if (Row3.two a b).sub .empty then G (.two a b) else 0) = 0 :=
      sumPairs_eq_zero (fun _ _ _ _ => rfl)
    have h3 : sumTriples N (fun a b c => if (Row3.three a b c).sub .empty then G (.three a b c) else 0) = 0 :=
      sumTriples_eq_zero (fun _ _ _ _ _ _ => rfl)
    rw [h1, h2, h3]; simp [Row3.sub, Row3.toList, sumSub, filterPred, row3OfList]
  | one u =>
    dsimp only [sumRows3]
    have h1 : sumRange N (fun i => if (Row3.one i).sub (.one u) then G (.one i) else 0) = G (.one u) := by
      have hc : ∀ i, i < N →
          (if (Row3.one i).sub (.one u) then G (.one i) else 0) =
          (if i = u then G (.one i) else 0) :=
        fun i _ => by simp [Row3.sub, Row3.mem]
      rw [sumRange_congr hc, sumRange_single hK]
    have h2 : sumPairs N (fun a b => if (Row3.two a b).sub (.one u) then G (.two a b) else 0) = 0 :=
      sumPairs_eq_zero (fun a b hab _ => by
        have h : (Row3.two a b).sub (.one u) = false := by
          simp [Row3.sub, Row3.mem]; omega
        rw [h]; rfl)
    have h3 : sumTriples N (fun a b c => if (Row3.three a b c).sub (.one u) then G (.three a b c) else 0) = 0 :=
      sumTriples_eq_zero (fun a b c hab _ _ => by
        have h : (Row3.three a b c).sub (.one u) = false := by
          simp [Row3.sub, Row3.mem]; omega
        rw [h]; rfl)
    rw [h1, h2, h3]
    simp only [Row3.sub, Row3.toList, Row3.mem, sumSub, beq_self_eq_true, Bool.false_eq_true,
               ite_true, ite_false, filterPred, row3OfList]
    omega
  | two u v =>
    obtain ⟨huv, hvN⟩ := hK
    have huN : u < N := Nat.lt_trans huv hvN
    have hne_vu : (v == u) = false := beq_false_of_ne (by omega)
    have hne_uv : (u == v) = false := beq_false_of_ne (by omega)
    dsimp only [sumRows3]
    have h1 : sumRange N (fun i => if (Row3.one i).sub (.two u v) then G (.one i) else 0) =
        G (.one u) + G (.one v) := by
      have hc : ∀ i, i < N →
          (if (Row3.one i).sub (.two u v) then G (.one i) else 0) =
          (if i = u then G (.one i) else 0) + (if i = v then G (.one i) else 0) := by
        intro i _
        by_cases hiu : i = u
        · subst hiu; simp [Row3.sub, Row3.mem, hne_uv]; omega
        · by_cases hiv : i = v
          · subst hiv; simp [Row3.sub, Row3.mem, hne_vu]; omega
          · have h1' : (i == u) = false := beq_false_of_ne hiu
            have h2' : (i == v) = false := beq_false_of_ne hiv
            simp [Row3.sub, Row3.mem, h1', h2', hiu, hiv]
      rw [sumRange_congr hc, sumRange_add_fn, sumRange_single huN, sumRange_single hvN]
    have h2 : sumPairs N (fun a b => if (Row3.two a b).sub (.two u v) then G (.two a b) else 0) =
        G (.two u v) := by
      have hc : ∀ a b, a < b → b < N →
          (if (Row3.two a b).sub (.two u v) then G (.two a b) else 0) =
          (if a = u ∧ b = v then G (.two a b) else 0) := by
        intro a b hab _
        by_cases h : a = u ∧ b = v
        · obtain ⟨rfl, rfl⟩ := h; simp [Row3.sub, Row3.mem]
        · have hf : (Row3.two a b).sub (.two u v) = false := by
            simp only [Row3.sub, Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
          rw [hf, ite_eq_right h]; rfl
      rw [sumPairs_congr hc, sumPairs_single huv hvN]
    have h3 : sumTriples N (fun a b c => if (Row3.three a b c).sub (.two u v) then G (.three a b c) else 0) = 0 :=
      sumTriples_eq_zero (fun a b c hab hbc _ => by
        have hf : (Row3.three a b c).sub (.two u v) = false := by
          simp only [Row3.sub, Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          omega
        rw [hf]; rfl)
    rw [h1, h2, h3]
    simp only [Row3.sub, Row3.toList, Row3.mem, sumSub, beq_self_eq_true, Bool.true_or, Bool.or_true,
               Bool.false_eq_true, ite_true, ite_false, filterPred, hne_vu, hne_uv, row3OfList]
    omega
  | three u v w =>
    obtain ⟨huv, hvw, hwN⟩ := hK
    have hvN : v < N := Nat.lt_trans hvw hwN
    have huN : u < N := Nat.lt_trans huv hvN
    have hne_uv : (u == v) = false := beq_false_of_ne (by omega)
    have hne_uw : (u == w) = false := beq_false_of_ne (by omega)
    have hne_vu : (v == u) = false := beq_false_of_ne (by omega)
    have hne_vw : (v == w) = false := beq_false_of_ne (by omega)
    have hne_wu : (w == u) = false := beq_false_of_ne (by omega)
    have hne_wv : (w == v) = false := beq_false_of_ne (by omega)
    dsimp only [sumRows3]
    have h1 : sumRange N (fun i => if (Row3.one i).sub (.three u v w) then G (.one i) else 0) =
        G (.one u) + G (.one v) + G (.one w) := by
      have hc : ∀ i, i < N →
          (if (Row3.one i).sub (.three u v w) then G (.one i) else 0) =
          (if i = u then G (.one i) else 0) + (if i = v then G (.one i) else 0) + (if i = w then G (.one i) else 0) := by
        intro i _
        by_cases hiu : i = u
        · subst hiu; simp [Row3.sub, Row3.mem, hne_uv, hne_uw]; omega
        · by_cases hiv : i = v
          · subst hiv; simp [Row3.sub, Row3.mem, hne_vu, hne_vw]; omega
          · by_cases hiw : i = w
            · subst hiw; simp [Row3.sub, Row3.mem, hne_wu, hne_wv]; omega
            · have f1 : (i == u) = false := beq_false_of_ne hiu
              have f2 : (i == v) = false := beq_false_of_ne hiv
              have f3 : (i == w) = false := beq_false_of_ne hiw
              simp [Row3.sub, Row3.mem, f1, f2, f3, hiu, hiv, hiw]
      rw [sumRange_congr hc, sumRange_add_fn, sumRange_add_fn,
          sumRange_single huN, sumRange_single hvN, sumRange_single hwN]
    have h2 : sumPairs N (fun a b => if (Row3.two a b).sub (.three u v w) then G (.two a b) else 0) =
        G (.two u v) + G (.two u w) + G (.two v w) := by
      have hc : ∀ a b, a < b → b < N →
          (if (Row3.two a b).sub (.three u v w) then G (.two a b) else 0) =
          (if a = u ∧ b = v then G (.two a b) else 0)
          + (if a = u ∧ b = w then G (.two a b) else 0)
          + (if a = v ∧ b = w then G (.two a b) else 0) := by
        intro a b hab _
        by_cases h12 : a = u ∧ b = v
        · have n1 : ¬ (a = u ∧ b = w) := by omega
          have n2 : ¬ (a = v ∧ b = w) := by omega
          rw [ite_eq_left h12, ite_eq_right n1, ite_eq_right n2]
          have ht : (Row3.two a b).sub (.three u v w) = true := by
            rw [h12.1, h12.2]; simp [Row3.sub, Row3.mem]
          rw [ht]; simp
        · by_cases h13 : a = u ∧ b = w
          · have n2 : ¬ (a = v ∧ b = w) := by omega
            rw [ite_eq_right h12, ite_eq_left h13, ite_eq_right n2]
            have ht : (Row3.two a b).sub (.three u v w) = true := by
              rw [h13.1, h13.2]; simp [Row3.sub, Row3.mem]
            rw [ht]; simp
          · by_cases h23 : a = v ∧ b = w
            · rw [ite_eq_right h12, ite_eq_right h13, ite_eq_left h23]
              have ht : (Row3.two a b).sub (.three u v w) = true := by
                rw [h23.1, h23.2]; simp [Row3.sub, Row3.mem]
              rw [ht]; simp
            · have hf : (Row3.two a b).sub (.three u v w) = false := by
                simp only [Row3.sub, Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                omega
              rw [hf, ite_eq_right h12, ite_eq_right h13, ite_eq_right h23]; rfl
      rw [sumPairs_congr hc, sumPairs_add_fn, sumPairs_add_fn,
          sumPairs_single huv hvN, sumPairs_single (Nat.lt_trans huv hvw) hwN, sumPairs_single hvw hwN]
    have h3 : sumTriples N (fun a b c => if (Row3.three a b c).sub (.three u v w) then G (.three a b c) else 0) =
        G (.three u v w) := by
      have hc : ∀ a b c, a < b → b < c → c < N →
          (if (Row3.three a b c).sub (.three u v w) then G (.three a b c) else 0) =
          (if a = u ∧ b = v ∧ c = w then G (.three a b c) else 0) := by
        intro a b c hab hbc _
        by_cases h : a = u ∧ b = v ∧ c = w
        · rw [ite_eq_left h]
          have ht : (Row3.three a b c).sub (.three u v w) = true := by
            rw [h.1, h.2.1, h.2.2]; simp [Row3.sub, Row3.mem]
          rw [ht]; rfl
        · have hf : (Row3.three a b c).sub (.three u v w) = false := by
            simp only [Row3.sub, Row3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
          rw [hf, ite_eq_right h]; rfl
      rw [sumTriples_congr hc, sumTriples_single huv hvw hwN]
    rw [h1, h2, h3]
    simp only [Row3.sub, Row3.toList, Row3.mem, sumSub, beq_self_eq_true, Bool.true_or, Bool.or_true,
               Bool.false_eq_true, ite_true, ite_false, filterPred, hne_uv, hne_uw, hne_vu, hne_vw,
               hne_wu, hne_wv, row3OfList]
    omega

/-- Exact pairwise centered-basis synthesis:
    summing `bernDiag I J + deltaW N I J` over all `I ⊆ K` and `J ⊆ L`, scaled by `17^{6 - |K| - |L|}`,
    reconstructs `muL3H4 N (unionRow3 K L)` identically for ALL valid `K, L : Row3`! -/
theorem sumRows3_sub_centered_eq_muL3H4 {N : Nat} {K L : Row3} (hK : K.valid N) (hL : L.valid N) :
    pow17 (6 - K.card - L.card) *
      sumRows3 N (fun I => if I.sub K then
        sumRows3 N (fun J => if J.sub L then bernDiag I J + deltaW N I J else 0)
      else 0) =
    muL3H4 N (unionRow3 K L) := by
  let U := unionRow3 K L
  have hU : StrictlySorted U := strictlySorted_unionSorted (strictlySorted_row3_toList hL)
  have hKU : ∀ z, K.mem z = true → memNat z U = true := by
    intro z hz; unfold U unionRow3
    rw [memNat_unionSorted, memNat_row3_toList]; simp [hz]
  have hLU : ∀ z, L.mem z = true → memNat z U = true := by
    intro z hz; unfold U unionRow3
    rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList]; simp [hz]
  have hKlen : K.toList.length ≤ 3 := by cases K <;> simp [Row3.toList]
  have hLlen : L.toList.length ≤ 3 := by cases L <;> simp [Row3.toList]
  have hKcard : K.toList.length = K.card := by cases K <;> rfl
  have hLcard : L.toList.length = L.card := by cases L <;> rfl
  rw [sumRows3_sub_eq_sumSub hK U hU hKU]
  have hinner : ∀ inI : Nat → Bool,
      sumRows3 N (fun J => if J.sub L then
        bernDiag (row3OfList (filterPred inI U)) J + deltaW N (row3OfList (filterPred inI U)) J
      else 0) =
      sumSub (fun x => L.mem x) U (fun inJ =>
        bernDiag (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U))
        + deltaW N (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U))) :=
    fun inI => sumRows3_sub_eq_sumSub hL U hU hLU _
  rw [sumSub_congr _ _ _ _ hinner]
  have hmemU_lt : ∀ x, memNat x U = true → x < N := by
    intro x hx
    unfold U unionRow3 at hx
    rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hx
    have hlt : ∀ {R : Row3}, R.valid N → R.mem x = true → x < N := by
      intro R hR hm
      cases R with
      | empty => simp [Row3.mem] at hm
      | one i => simp [Row3.mem] at hm; subst hm; exact hR
      | two a b =>
        simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at hm
        obtain ⟨hab, hb⟩ := hR
        rcases hm with rfl | rfl <;> omega
      | three a b c =>
        simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at hm
        obtain ⟨hab, hbc, hc⟩ := hR
        rcases hm with (rfl | rfl) | rfl <;> omega
    rcases hx with h | h
    · exact hlt hK h
    · exact hlt hL h
  have hfiltK_len : (filterPred (fun x => K.mem x) U).length ≤ 3 := by
    have heq : filterPred (fun x => K.mem x) U = K.toList :=
      strictlySorted_ext (strictlySorted_filterPred _ hU) (strictlySorted_row3_toList hK)
        (fun z => by rw [memNat_filterPred, memNat_row3_toList]; cases h : K.mem z <;> simp [h, hKU])
    rw [heq]; exact hKlen
  have hfiltL_len : (filterPred (fun x => L.mem x) U).length ≤ 3 := by
    have heq : filterPred (fun x => L.mem x) U = L.toList :=
      strictlySorted_ext (strictlySorted_filterPred _ hU) (strictlySorted_row3_toList hL)
        (fun z => by rw [memNat_filterPred, memNat_row3_toList]; cases h : L.mem z <;> simp [h, hLU])
    rw [heq]; exact hLlen
  have hpoint : ∀ (inI inJ : Nat → Bool),
      (∀ z, inI z = true → K.mem z = true ∧ memNat z U = true) →
      (∀ z, inJ z = true → L.mem z = true ∧ memNat z U = true) →
      bernDiag (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U))
      + deltaW N (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U)) =
      bernEval inI inJ U + chiEval inI inJ (fPert N) U := by
    intro inI inJ hIK hJL
    let I := row3OfList (filterPred inI U)
    let J := row3OfList (filterPred inJ U)
    have hIlen : (filterPred inI U).length ≤ 3 :=
      Nat.le_trans (filterPred_sub_length U (fun x hx => (hIK x hx).1)) hfiltK_len
    have hJlen : (filterPred inJ U).length ≤ 3 :=
      Nat.le_trans (filterPred_sub_length U (fun x hx => (hJL x hx).1)) hfiltL_len
    have hIval : I.valid N :=
      row3OfList_valid (strictlySorted_filterPred inI hU) hIlen
        (fun x hx => by rw [memNat_filterPred, Bool.and_eq_true] at hx; exact hmemU_lt x hx.2)
    have hJval : J.valid N :=
      row3OfList_valid (strictlySorted_filterPred inJ hU) hJlen
        (fun x hx => by rw [memNat_filterPred, Bool.and_eq_true] at hx; exact hmemU_lt x hx.2)
    have hImem : ∀ z, I.mem z = inI z := by
      intro z
      rw [← memNat_row3_toList, row3OfList_toList hIlen, memNat_filterPred]
      cases hz : inI z with
      | false => simp
      | true => simp [(hIK z hz).2]
    have hJmem : ∀ z, J.mem z = inJ z := by
      intro z
      rw [← memNat_row3_toList, row3OfList_toList hJlen, memNat_filterPred]
      cases hz : inJ z with
      | false => simp
      | true => simp [(hJL z hz).2]
    have hUij : unionRow3 I J = filterPred (fun x => inI x || inJ x) U := by
      apply strictlySorted_ext
        (strictlySorted_unionSorted (strictlySorted_row3_toList hJval))
        (strictlySorted_filterPred _ hU)
      intro z
      simp only [memNat_unionSorted, memNat_row3_toList, memNat_filterPred, hImem z, hJmem z]
      cases h1 : inI z with
      | true => simp [(hIK z h1).2]
      | false =>
        cases h2 : inJ z with
        | true => simp [(hJL z h2).2]
        | false => simp
    have hb : bernDiag I J = bernEval inI inJ U := by
      rw [← bernEval_eq_bernDiag hIval hJval, hUij,
          bernEval_congr_pred (fun z _ => hImem z) (fun z _ => hJmem z),
          ← bernEval_skip_extra inI inJ U]
    have hd : deltaW N I J = chiEval inI inJ (fPert N) U := by
      unfold deltaW
      rw [hUij, chiEval_congr_pred (fun z _ => hImem z) (fun z _ => hJmem z) (fun _ => rfl),
          ← chiEval_skip_extra inI inJ (fPert N) U]
    rw [hb, hd]
  have hsum_eq :
      sumSub (fun x => K.mem x) U (fun inI =>
        sumSub (fun x => L.mem x) U (fun inJ =>
          bernDiag (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U))
          + deltaW N (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U)))) =
      sumSub (fun x => K.mem x) U (fun inI =>
        sumSub (fun x => L.mem x) U (fun inJ => bernEval inI inJ U + chiEval inI inJ (fPert N) U)) := by
    apply sumSub_congr_supported; intro inI hIK
    apply sumSub_congr_supported; intro inJ hJL
    exact hpoint inI inJ hIK hJL
  rw [hsum_eq]
  have hsplit :
      sumSub (fun x => K.mem x) U (fun inI =>
        sumSub (fun x => L.mem x) U (fun inJ => bernEval inI inJ U + chiEval inI inJ (fPert N) U)) =
      sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => bernEval inI inJ U))
      + sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEval inI inJ (fPert N) U)) := by
    rw [sumSub_congr _ _ _ _ (fun _ => sumSub_add _ _ _ _), sumSub_add]
  rw [hsplit, sumSub_bernEval _ _ U hU, sumSub_chiEval _ _ U hU (fPert N)]
  have hfiltKL : filterPred (fun x => K.mem x || L.mem x) U = U := by
    apply strictlySorted_ext (strictlySorted_filterPred _ hU) hU
    intro z; rw [memNat_filterPred]
    cases h : memNat z U with
    | false => simp
    | true =>
      have hor : (K.mem z || L.mem z) = true := by
        unfold U unionRow3 at h
        rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList] at h
        exact h
      simp [hor]
  rw [hfiltKL]
  have hcb_eq : countBoth (fun x => K.mem x) (fun x => L.mem x) U =
      countBoth (fun x => memNat x K.toList) (fun x => memNat x L.toList) (unionSorted K.toList L.toList) := by
    have h1 : ∀ V : List Nat,
        countBoth (fun x => K.mem x) (fun x => L.mem x) V =
        countBoth (fun x => memNat x K.toList) (fun x => memNat x L.toList) V := by
      intro V; induction V with
      | nil => rfl
      | cons x xs ih => simp only [countBoth, memNat_row3_toList, ih]
    exact h1 U
  have hlen_sum := length_unionSorted_add_inter K.toList L.toList
    (strictlySorted_row3_toList hK) (strictlySorted_row3_toList hL)
  rw [hKcard, hLcard] at hlen_sum
  have hUlen_le : U.length ≤ 6 := by
    have : U.length ≤ K.card + L.card := by unfold U unionRow3; omega
    omega
  have hexp : (6 - K.card - L.card) + countBoth (fun x => K.mem x) (fun x => L.mem x) U = 6 - U.length := by
    rw [hcb_eq]; unfold U unionRow3 at hUlen_le ⊢; omega
  have hcomb :
      pow17 (6 - K.card - L.card) * (8 * pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) +
        pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) * fPert N U) =
      pow17 (6 - U.length) * (8 + fPert N U) := by
    have hfact : 8 * pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) +
        pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) * fPert N U =
        pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) * (8 + fPert N U) := by
      rw [Int.mul_add, Int.mul_comm 8]
    rw [hfact, ← Int.mul_assoc, ← pow17_add, hexp]
  rw [hcomb, ← muL3H4_eq_bern_plus_pert N U]

/-- Exact global centered-basis quadratic form identity for `quadL3 N (muL3H4 N) v`! -/
theorem quadL3_muL3H4_eq_centered (N : Nat) (v : Row3 → Int) :
    quadL3 N (muL3H4 N) v =
    sumRows3 N (fun I => sumRows3 N (fun J => W3 N v I * W3 N v J * (bernDiag I J + deltaW N I J))) := by
  symm
  have hW : ∀ I J : Row3,
      W3 N v I * W3 N v J * (bernDiag I J + deltaW N I J) =
      sumRows3 N (fun K => sumRows3 N (fun L =>
        (if I.sub K then pow17 (3 - K.card) * v K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v L else 0) *
        (bernDiag I J + deltaW N I J))) := by
    intro I J
    unfold W3
    rw [← sumRows3_mul_sumRows3, ← sumRows3_mul_right]
    apply sumRows3_congr; intro K _
    rw [← sumRows3_mul_right]
  rw [sumRows3_congr (fun I _ => sumRows3_congr (fun J _ => hW I J))]
  have hswap1 : ∀ I : Row3,
      sumRows3 N (fun J => sumRows3 N (fun K => sumRows3 N (fun L =>
        (if I.sub K then pow17 (3 - K.card) * v K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v L else 0) *
        (bernDiag I J + deltaW N I J)))) =
      sumRows3 N (fun K => sumRows3 N (fun L => sumRows3 N (fun J =>
        (if I.sub K then pow17 (3 - K.card) * v K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v L else 0) *
        (bernDiag I J + deltaW N I J)))) := by
    intro I
    rw [sumRows3_swap_sumRows3]
    apply sumRows3_congr; intro K _
    exact sumRows3_swap_sumRows3 N _
  rw [sumRows3_congr (fun I _ => hswap1 I)]
  rw [sumRows3_swap_sumRows3]
  apply sumRows3_congr; intro K hK
  rw [sumRows3_swap_sumRows3]
  apply sumRows3_congr; intro L hL
  have hKcard : K.card ≤ 3 := by cases K <;> simp [Row3.card]
  have hLcard : L.card ≤ 3 := by cases L <;> simp [Row3.card]
  have hfactor : ∀ I J : Row3,
      (if I.sub K then pow17 (3 - K.card) * v K else 0) *
      (if J.sub L then pow17 (3 - L.card) * v L else 0) *
      (bernDiag I J + deltaW N I J) =
      (v K * v L * pow17 (6 - K.card - L.card)) *
      (if I.sub K then (if J.sub L then bernDiag I J + deltaW N I J else 0) else 0) := by
    intro I J
    by_cases h1 : I.sub K = true
    · by_cases h2 : J.sub L = true
      · simp only [h1, h2, ite_true]
        have hp : pow17 (3 - K.card) * pow17 (3 - L.card) = pow17 (6 - K.card - L.card) := by
          rw [← pow17_add]; congr 1; omega
        rw [← hp]; ac_rfl
      · simp [h1, h2]
    · simp [h1]
  have hsimp :
      sumRows3 N (fun I => sumRows3 N (fun J =>
        (if I.sub K then pow17 (3 - K.card) * v K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v L else 0) *
        (bernDiag I J + deltaW N I J))) =
      (v K * v L * pow17 (6 - K.card - L.card)) *
      sumRows3 N (fun I => if I.sub K then
        sumRows3 N (fun J => if J.sub L then bernDiag I J + deltaW N I J else 0)
      else 0) := by
    rw [sumRows3_congr (fun I _ => sumRows3_congr (fun J _ => hfactor I J))]
    rw [sumRows3_congr (fun I _ => sumRows3_mul_left N _ _), sumRows3_mul_left]
    congr 1
    apply sumRows3_congr; intro I _
    by_cases h1 : I.sub K = true
    · simp [h1]
    · rw [ite_eq_right h1]
      dsimp only [sumRows3]
      rw [ite_eq_right h1,
          sumRange_eq_zero (fun _ _ => ite_eq_right h1),
          sumPairs_eq_zero (fun _ _ _ _ => ite_eq_right h1),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => ite_eq_right h1)]; rfl
  rw [hsimp, Int.mul_assoc, sumRows3_sub_centered_eq_muL3H4 hK hL]

end Lasserre3H4
