import Z4RankObstruction
import Z4Pow4LRATData

/-!
# Exact Closure `α_4(Z_4^4) = 128`, Clebsch Dichotomy, & All-`n` Hadamard-Rank Phase Transition

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(axioms strictly within `[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of:

1. **Universal Walsh–Character Hyperplane Lemma (`walsh_character_hyperplane`, all `n ≥ 1`):**
   Every linear subspace `U ⊆ F_2^{n+1}` with `2^n ∉ U` admits `φ ∈ F_2^n` with
   `⟨(1, φ), u⟩ = 0` for all `u ∈ U`.
2. **Universal Bipartite Dominance of Half-Cubes (`halfCube_hyperplane_dominated`, all `n ≥ 1`):**
   Every half-cube `F ⊆ F_2^n` (`2 |F| = 2^n`) admits `φ ∈ F_2^n` such that every avoided
   direction `d ∈ A(F)` satisfies `⟨φ, d⟩ = 1`.
3. **Clebsch Dichotomy on `F_2^4` (`clebsch_dichotomy_f2_4`):**
   For EVERY subset `F ⊆ F_2^4`, either `|F| ≤ 5` (attained sharply by the Folded 5-Cube /
   Clebsch graph `α(Clebsch) = 5`), OR there exists `φ ∈ F_2^4 \ {0}` such that `⟨φ, d⟩ = 1`
   for EVERY avoided direction `d ∈ A(F)` (zero brute-force enumeration of `2^16` subsets!).
4. **Tensor-Orthogonality Hadamard-Product Rank Bound (`hadamard_bound_general`, `hadamard_bound_heavy`):**
   Pure zero-matrix-library Kronecker-product proof giving `m ≤ (n + 1)^2` in general and
   `m ≤ n^2` in the heavy-fiber regime.
5. **All-`n ≥ 7` Exponential Sub-Half-Density Theorem (`z4Pow_exponential_subhalf_ge_7`):**
   For EVERY `n ≥ 7` and EVERY 4-AP-free `S ⊆ (Z/4Z)^n`:
     `|S| ≤ 2^(2n-1) - (2^(n-1) - n^2 - 1) < 4^n / 2`.
6. **Exact Closure of `Q13` (`exact_Z4Pow4_128 : (Z4Pow 4).ExactMax 128`) & Extremal Rigidity:**
   - Explicit palindromic 16-hyperplane 128-element 4-AP-free witness (`lower_Z4Pow4_128`).
   - Sharp heavy-fiber ceiling `|H| ≤ 11` via `GL(4, 2)` 2-orbit reduction + 2 pure-RUP LRAT
     certificates (`322` + `454` steps, `0` RAT steps), forcing `|S| ≤ 124 < 128` whenever any
     fiber has `≥ 9` elements (`z4Pow4_heavy_card_le_124`).
   - Extremal Balanced Rigidity (`z4Pow4_extremal_balanced`): EVERY 128-element 4-AP-free subset
     of `(Z/4Z)^4` has EXACTLY `8` elements in EVERY one of the 16 fibers!
   - Master Three-Regime Phase Transition (`z4Pow_three_regime_phase_transition`):
     Regime I (`n = 1, 2, 3`: `3, 10, 36 > 4^n/2`), Regime II (`n = 4`: exact `128 = 4^4/2`),
     Regime III (`∀ n ≥ 7`: exponential deficit `≥ 2^(n-1) - n^2 - 1` below `4^n/2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace Z4Pow4ExactAndHadamard

open Order64Abelian Exponent4GroupBound Z4RankObstruction LeanLRAT Z4Pow4LRATData

/-! ## Section 1. Clean Bitwise, Sum, & `Z4Pow` Helpers -/

theorem pow2_pos' (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

theorem xor_self' (a : Nat) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem xor_assoc' (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem xor_invol_right' (a d : Nat) : (a ^^^ d) ^^^ d = a := by
  rw [xor_assoc', xor_self', Nat.xor_zero]

private theorem xor_invol_left' (a d : Nat) : d ^^^ (d ^^^ a) = a := by
  rw [← xor_assoc', xor_self', Nat.zero_xor]

theorem xor_eq_zero_iff' {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun z => z.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl; exact xor_self' a

private theorem xor_cancel_right' {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (fun z => z ^^^ c) h
  simpa [xor_invol_right'] using this

private theorem xor_cancel_left' {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  have := congrArg (fun z => c ^^^ z) h
  simpa [xor_invol_left'] using this

private theorem land_lt_pow2' {a b n : Nat} (ha : a < 2 ^ n) : a &&& b < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem lor_pow2_lt {n d : Nat} (hd : d < 2 ^ n) : (2 ^ n ||| d) < 2 ^ (n + 1) := by
  have h1 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  have h2 : d < 2 ^ (n + 1) := Nat.lt_trans hd h1
  exact Nat.or_lt_two_pow h1 h2

private theorem testBit_pow2 (n i : Nat) : (2 ^ n).testBit i = decide (i = n) := by
  have hpow : 2 ^ n = 1 <<< n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, testBit_shiftLeft_one]

private theorem xor_lt16 {a b : Nat} (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 :=
  Nat.xor_lt_two_pow (n := 4) ha hb

theorem testBit_lor_pow2_self (n d : Nat) (_hd : d < 2 ^ n) :
    (2 ^ n ||| d).testBit n = true := by
  rw [Nat.testBit_or, testBit_pow2]; simp

theorem testBit_lor_pow2_lt (n d i : Nat) (hi : i < n) :
    (2 ^ n ||| d).testBit i = d.testBit i := by
  rw [Nat.testBit_or, testBit_pow2]
  have hne : i ≠ n := by omega
  simp [hne]

theorem lor_pow2_mod (n d : Nat) (hd : d < 2 ^ n) :
    (2 ^ n ||| d) % 2 ^ n = d := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and]
    exact testBit_lor_pow2_lt n d i hi
  · simp only [hi, decide_false, Bool.false_and]
    exact (testBit_eq_false_of_lt_pow hd (by omega)).symm

private theorem parityDot_congr_lt {n a1 a2 b1 b2 : Nat}
    (ha : ∀ i, i < n → a1.testBit i = a2.testBit i)
    (hb : ∀ i, i < n → b1.testBit i = b2.testBit i) :
    parityDot n a1 b1 = parityDot n a2 b2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [parityDot]
    rw [ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)),
        ha k (Nat.lt_succ_self k), hb k (Nat.lt_succ_self k)]

theorem parityDot_succ_lor_pow2 (n φ u : Nat) (hφ : φ < 2 ^ n) :
    parityDot (n + 1) (2 ^ n ||| φ) u = xor (parityDot n φ (u % 2 ^ n)) (u.testBit n) := by
  simp only [parityDot, testBit_lor_pow2_self n φ hφ, Bool.true_and]
  congr 1
  apply parityDot_congr_lt
  · intro i hi; exact testBit_lor_pow2_lt n φ i hi
  · intro i hi; rw [Nat.testBit_mod_two_pow]; simp [hi]

theorem nodup_filter' {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l; induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h; rw [List.nodup_cons] at h; simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem nodup_map_inj' {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l; induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h; rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

def sumN {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumN f xs

theorem sumN_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumN f l ≤ sumN g l := by
  intro l; induction l with
  | nil => intro _; exact Nat.le_refl 0
  | cons x xs ih =>
    intro h; simp only [sumN]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumN_const {α : Type} (c : Nat) :
    ∀ l : List α, sumN (fun _ => c) l = l.length * c := by
  intro l; induction l with
  | nil => simp [sumN]
  | cons _ xs ih => simp only [sumN, ih, List.length_cons, Nat.succ_mul]; omega

private theorem sumN_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumN (fun x => f x + g x) l = sumN f l + sumN g l := by
  intro l; induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumN, ih]; omega

theorem sumN_filter_split {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ l : List α, sumN f l = sumN f (l.filter p) + sumN f (l.filter (fun x => !(p x))) := by
  intro l; induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumN, List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, sumN]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sumN]; omega

private theorem sumN_eq_of_le_of_sum_eq {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumN f l = sumN g l → ∀ x ∈ l, f x = g x := by
  intro l; induction l with
  | nil => intro _ _ _ hm; cases hm
  | cons a as ih =>
    intro hle hsum x hx
    simp only [sumN] at hsum
    have ha := hle a List.mem_cons_self
    have hrest := sumN_le f g as (fun y hy => hle y (List.mem_cons_of_mem a hy))
    cases List.mem_cons.mp hx with
    | inl hxa => subst hxa; omega
    | inr hmem => exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) (by omega) x hmem

theorem sumN_perm {α : Type} (f : α → Nat) {l1 l2 : List α} (hp : l1.Perm l2) :
    sumN f l1 = sumN f l2 := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [sumN, ih]
  | swap _ _ _ => simp only [sumN]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumN_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ l : List α, sumN f (l.map g) = sumN (fun x => f (g x)) l := by
  intro l; induction l with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, sumN, ih]

private theorem sumN_indicator_eq_filter_len {α : Type} (p : α → Bool) :
    ∀ l : List α, sumN (fun x => if p x then 1 else 0) l = (l.filter p).length := by
  intro l; induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumN, List.filter_cons]
    cases p x <;> simp [ih]; omega

def sumI {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumI f xs

theorem sumI_const {α : Type} (c : Int) :
    ∀ l : List α, sumI (fun _ => c) l = (l.length : Int) * c := by
  intro l; induction l with
  | nil => simp [sumI]
  | cons _ xs ih =>
    simp only [sumI, ih, List.length_cons]
    have hadd : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := Int.natCast_add xs.length 1
    rw [hadd, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumI_add {α : Type} (f g : α → Int) :
    ∀ l : List α, sumI (fun x => f x + g x) l = sumI f l + sumI g l := by
  intro l; induction l with
  | nil => simp [sumI]
  | cons _ xs ih => simp only [sumI, ih]; omega

private theorem sumI_neg {α : Type} (f : α → Int) :
    ∀ l : List α, sumI (fun x => -(f x)) l = -(sumI f l) := by
  intro l; induction l with
  | nil => simp [sumI]
  | cons _ xs ih => simp only [sumI, ih]; omega

theorem sumI_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ l : List α, sumI (fun x => c * f x) l = c * sumI f l := by
  intro l; induction l with
  | nil => simp [sumI]
  | cons _ xs ih => simp only [sumI, ih, Int.mul_add]

theorem sumI_congr {α : Type} {f g : α → Int} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → sumI f l = sumI g l := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h; simp only [sumI]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumI_perm {α : Type} (f : α → Int) {l1 l2 : List α} (hp : l1.Perm l2) :
    sumI f l1 = sumI f l2 := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [sumI, ih]
  | swap _ _ _ => simp only [sumI]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumI_map {α β : Type} (f : β → Int) (g : α → β) :
    ∀ l : List α, sumI f (l.map g) = sumI (fun x => f (g x)) l := by
  intro l; induction l with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, sumI, ih]

theorem sumI_swap {α β : Type} (F : α → β → Int) :
    ∀ (l1 : List α) (l2 : List β),
      sumI (fun x => sumI (fun y => F x y) l2) l1 =
      sumI (fun y => sumI (fun x => F x y) l1) l2 := by
  intro l1; induction l1 with
  | nil =>
    intro l2
    have hz : sumI (fun _ : β => (0 : Int)) l2 = 0 := by
      rw [sumI_const, Int.mul_zero]
    simpa [sumI] using hz.symm
  | cons a as ih =>
    intro l2
    simp only [sumI, ih l2]
    exact (sumI_add (fun y => F a y) (fun y => sumI (fun x => F x y) as) l2).symm

private theorem exists_pos_of_sumI_pos {α : Type} (f : α → Int) :
    ∀ l : List α, 0 < sumI f l → ∃ x ∈ l, 0 < f x := by
  intro l; induction l with
  | nil => intro h; simp [sumI] at h
  | cons a as ih =>
    intro h; simp only [sumI] at h
    by_cases ha : 0 < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hpos⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, hpos⟩

private theorem sumI_single_nonzero {α : Type} [DecidableEq α] (a : α) (v : Int) :
    ∀ l : List α, l.Nodup → a ∈ l →
      sumI (fun x => if x = a then v else 0) l = v := by
  intro l; induction l with
  | nil => intro _ hm; cases hm
  | cons u us ih =>
    intro hnd hm; rw [List.nodup_cons] at hnd
    simp only [sumI]
    cases List.mem_cons.mp hm with
    | inl hua =>
      subst hua
      have hrest : sumI (fun x => if x = a then v else 0) us = 0 := by
        rw [sumI_congr (g := fun _ => (0 : Int)) us (fun y hy => by
          have hne : y ≠ a := fun heq => hnd.1 (heq ▸ hy)
          simp [hne]), sumI_const, Int.mul_zero]
      simp only [↓reduceIte, hrest, Int.add_zero]
    | inr hmem =>
      have hne : u ≠ a := fun heq => hnd.1 (heq ▸ hmem)
      simp [hne, ih hnd.2 hmem]

/-- Local copy of `Z4Pow` coordinates matching `Z4RankObstruction`. -/
def z4C' (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val / 2 ^ n
def z4V' (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val % 2 ^ n

theorem z4C'_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4C' n x < 2 ^ n :=
  Nat.div_lt_of_lt_mul x.isLt

theorem z4V'_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4V' n x < 2 ^ n :=
  Nat.mod_lt _ (pow2_pos' n)

def z4Pack' (n : Nat) (c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) : Fin (2 ^ n * 2 ^ n) :=
  ⟨c * 2 ^ n + v, by
    have hm : (c + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hm; omega⟩

theorem z4C'_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4C' n (z4Pack' n c v hc hv) = c := by
  dsimp only [z4C', z4Pack']
  rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos' n), Nat.div_eq_of_lt hv, Nat.add_zero]

theorem z4V'_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4V' n (z4Pack' n c v hc hv) = v := by
  dsimp only [z4V', z4Pack']
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem z4Pack'_eta (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) :
    z4Pack' n (z4C' n x) (z4V' n x) (z4C'_lt n x) (z4V'_lt n x) = x := by
  apply Fin.ext
  change x.val / 2 ^ n * 2 ^ n + x.val % 2 ^ n = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem z4Pack'_ext {n c1 v1 c2 v2 : Nat} {hc1 : c1 < 2 ^ n} {hv1 : v1 < 2 ^ n}
    {hc2 : c2 < 2 ^ n} {hv2 : v2 < 2 ^ n} (hc : c1 = c2) (hv : v1 = v2) :
    z4Pack' n c1 v1 hc1 hv1 = z4Pack' n c2 v2 hc2 hv2 := by
  apply Fin.ext; dsimp only [z4Pack']; rw [hc, hv]

theorem sliceAt_eq' (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool)
    (c v : Fin (2 ^ n)) :
    sliceAt n S c v = S (z4Pack' n c.val v.val c.isLt v.isLt) := rfl

theorem z4Pow_mul_pack' (n c1 v1 c2 v2 : Nat)
    (hc1 : c1 < 2 ^ n) (hv1 : v1 < 2 ^ n) (hc2 : c2 < 2 ^ n) (hv2 : v2 < 2 ^ n) :
    (Z4Pow n).mul (z4Pack' n c1 v1 hc1 hv1) (z4Pack' n c2 v2 hc2 hv2) =
      z4Pack' n (c1 ^^^ c2) (v1 ^^^ v2 ^^^ (c1 &&& c2))
        (Nat.xor_lt_two_pow hc1 hc2)
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv1 hv2) (land_lt_pow2' hc1)) := by
  apply Fin.ext
  change ((z4C' n (z4Pack' n c1 v1 hc1 hv1) ^^^ z4C' n (z4Pack' n c2 v2 hc2 hv2)) * 2 ^ n +
    (z4V' n (z4Pack' n c1 v1 hc1 hv1) ^^^ z4V' n (z4Pack' n c2 v2 hc2 hv2) ^^^
      (z4C' n (z4Pack' n c1 v1 hc1 hv1) &&& z4C' n (z4Pack' n c2 v2 hc2 hv2)))) =
    (c1 ^^^ c2) * 2 ^ n + (v1 ^^^ v2 ^^^ (c1 &&& c2))
  rw [z4C'_pack, z4C'_pack, z4V'_pack, z4V'_pack]

/-- Partition cardinality of `S` on `Z4Pow n` as `sumN` over all `2^n` fibers. -/
theorem subsetCard_eq_sumN_slices (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) :
    subsetCard S = sumN (fun c => subsetCard (sliceAt n S c)) (List.finRange (2 ^ n)) := by
  let pairs : List (Fin (2 ^ n * 2 ^ n)) :=
    (List.finRange (2 ^ n)).flatMap fun c =>
      (List.finRange (2 ^ n)).map fun v => z4Pack' n c.val v.val c.isLt v.isLt
  have hsum_flat : ∀ (cs : List (Fin (2 ^ n))),
      ((cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4Pack' n c.val v.val c.isLt v.isLt).filter S).length =
      sumN (fun c => subsetCard (sliceAt n S c)) cs := by
    intro cs; induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
        List.length_map, sumN, ih, subsetCard]
      rfl
  rw [← hsum_flat (List.finRange (2 ^ n))]
  have hnd_pairs : pairs.Nodup := by
    dsimp only [pairs]
    have haux : ∀ cs : List (Fin (2 ^ n)), cs.Nodup →
        (cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4Pack' n c.val v.val c.isLt v.isLt).Nodup := by
      intro cs; induction cs with
      | nil => intro _; exact List.nodup_nil
      | cons c rest ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj' (fun v1 v2 h => Fin.ext (by have := congrArg (z4V' n) h; simpa [z4V'_pack] using this)) _ (List.nodup_finRange _),
          ih hnd.2, fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c2, hc2, hy2⟩ := List.mem_flatMap.mp hy
        obtain ⟨v2, _, heq⟩ := List.mem_map.mp hy2
        have hcEq : c = c2 := by
          apply Fin.ext
          have := congrArg (z4C' n) heq
          simpa [z4C'_pack] using this.symm
        exact hnd.1 (hcEq ▸ hc2)
    exact haux _ (List.nodup_finRange _)
  have hperm : pairs.Perm (List.finRange (2 ^ n * 2 ^ n)) :=
    (List.perm_ext_iff_of_nodup hnd_pairs (List.nodup_finRange _)).mpr fun x =>
      ⟨fun _ => List.mem_finRange x, fun _ => List.mem_flatMap.mpr
        ⟨⟨z4C' n x, z4C'_lt n x⟩, List.mem_finRange _, List.mem_map.mpr
          ⟨⟨z4V' n x, z4V'_lt n x⟩, List.mem_finRange _, z4Pack'_eta n x⟩⟩⟩
  exact (hperm.filter S).length_eq.symm

/-- Left-translation by `e` in `Z4Pow n` preserves `AP4Free` and `subsetCard`. -/
theorem z4Pow_leftMul_pres' {n : Nat} (e : Fin (2 ^ n * 2 ^ n))
    {S : Fin (2 ^ n * 2 ^ n) → Bool} (hfree : (Z4Pow n).AP4Free S) :
    (Z4Pow n).AP4Free (fun x => S ((Z4Pow n).mul e x)) ∧
    subsetCard (fun x => S ((Z4Pow n).mul e x)) = subsetCard S := by
  let G := Z4Pow n
  constructor
  · intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    have h1 : G.mul (G.mul e a) g = G.mul e (G.mul a g) := G.mul_assoc e a g
    have h2 : G.mul (G.mul (G.mul e a) g) g = G.mul e (G.mul (G.mul a g) g) := by
      rw [h1, G.mul_assoc]
    have h3 : G.mul (G.mul (G.mul (G.mul e a) g) g) g = G.mul e (G.mul (G.mul (G.mul a g) g) g) := by
      rw [h2, G.mul_assoc]
    apply hfree
    refine ⟨G.mul e a, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; exact m1
    · rw [h2]; exact m2
    · rw [h3]; exact m3
    · rw [h1]; intro h; exact d01 (G.mul_left_cancel h)
    · rw [h2]; intro h; exact d02 (G.mul_left_cancel h)
    · rw [h3]; intro h; exact d03 (G.mul_left_cancel h)
    · rw [h2, h1]; intro h; exact d12 (G.mul_left_cancel h)
    · rw [h3, h1]; intro h; exact d13 (G.mul_left_cancel h)
    · rw [h3, h2]; intro h; exact d23 (G.mul_left_cancel h)
  · have hnd : ((List.finRange (2 ^ n * 2 ^ n)).map (G.mul e)).Nodup :=
      nodup_map_inj' (fun _ _ h => G.mul_left_cancel h) _ (List.nodup_finRange _)
    have hperm : ((List.finRange (2 ^ n * 2 ^ n)).map (G.mul e)).Perm (List.finRange (2 ^ n * 2 ^ n)) :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun y =>
        ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr
          ⟨G.mul (G.inv e) y, List.mem_finRange _, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩⟩
    have hlen := (hperm.filter S).length_eq
    rw [List.filter_map, List.length_map] at hlen
    exact hlen

/-! ## Section 2. Universal Walsh–Character Hyperplane Theorem & Bipartite Dominance (`∀ n ≥ 1`) -/

def walshSign (b : Bool) : Int := if b then -1 else 1

theorem walshSign_xor (a b : Bool) :
    walshSign (xor a b) = walshSign a * walshSign b := by
  cases a <;> cases b <;> rfl

private theorem exists_bit_true_of_pos {n x : Nat} (hx : x < 2 ^ n) (hpos : x ≠ 0) :
    ∃ k : Nat, k < n ∧ x.testBit k = true := by
  induction n generalizing x with
  | zero => simp at hx; omega
  | succ m ih =>
    by_cases htop : x.testBit m = true
    · exact ⟨m, Nat.lt_succ_self m, htop⟩
    · have htopF : x.testBit m = false := by cases h : x.testBit m <;> simp_all
      have hlt : x < 2 ^ m := by
        have hlo : x % 2 ^ m = x := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_mod_two_pow]
          by_cases hi : i < m
          · simp [hi]
          · simp only [hi, decide_false, Bool.false_and]
            by_cases heq : i = m
            · subst heq; exact htopF.symm
            · exact (testBit_eq_false_of_lt_pow hx (by omega)).symm
        rw [← hlo]; exact Nat.mod_lt x (pow2_pos' m)
      obtain ⟨k, hkm, hkbit⟩ := ih hlt hpos
      exact ⟨k, by omega, hkbit⟩

private theorem parityDot_unitBit (n k x : Nat) (hk : k < n) :
    parityDot n (1 <<< k) x = x.testBit k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [parityDot, testBit_shiftLeft_one]
    by_cases hkm : k = m
    · subst hkm
      have hzero : parityDot k (1 <<< k) x = false := by
        have haux : ∀ j, j ≤ k → parityDot j (1 <<< k) x = false := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr; simp only [parityDot, ihr (by omega), testBit_shiftLeft_one,
              show r ≠ k by omega, decide_false, Bool.false_and, Bool.xor_false]
        exact haux k (Nat.le_refl k)
      simp [hzero]
    · have hlt : k < m := by omega
      simp [show m ≠ k by omega, ih hlt]

/-- Exact Walsh character orthogonality on `Fin (2^n)` for EVERY `n : Nat`. -/
theorem walsh_ortho_pow2 (n x : Nat) (hx : x < 2 ^ n) :
    sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot n φ.val x)) (List.finRange (2 ^ n)) =
      if x = 0 then (2 ^ n : Int) else 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [↓reduceIte]
    have hcongr := sumI_congr (f := fun φ : Fin (2 ^ n) => walshSign (parityDot n φ.val 0))
      (g := fun _ => (1 : Int)) (List.finRange (2 ^ n))
      (fun φ _ => by rw [parityDot_zero_right]; rfl)
    rw [hcongr, sumI_const, List.length_finRange, Int.mul_one]
    exact Int.natCast_pow 2 n
  · simp only [hx0, ↓reduceIte]
    obtain ⟨k, hkn, hkbit⟩ := exists_bit_true_of_pos hx hx0
    have he_lt : 1 <<< k < 2 ^ n := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hkn
    let shift : Fin (2 ^ n) → Fin (2 ^ n) :=
      fun φ => ⟨φ.val ^^^ (1 <<< k), Nat.xor_lt_two_pow φ.isLt he_lt⟩
    have hinv : ∀ φ, shift (shift φ) = φ := fun φ => Fin.ext (xor_invol_right' φ.val (1 <<< k))
    have hinj : ∀ a b, shift a = shift b → a = b := fun a b h => by
      have := congrArg shift h; rw [hinv, hinv] at this; exact this
    have hperm : ((List.finRange (2 ^ n)).map shift).Perm (List.finRange (2 ^ n)) :=
      (List.perm_ext_iff_of_nodup (nodup_map_inj' hinj _ (List.nodup_finRange _)) (List.nodup_finRange _)).mpr
        fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨shift y, List.mem_finRange _, hinv y⟩⟩
    let S := sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot n φ.val x)) (List.finRange (2 ^ n))
    have hneg : S = -S := by
      have h1 : S = sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot n (shift φ).val x)) (List.finRange (2 ^ n)) := by
        dsimp only [S]; rw [← sumI_perm _ hperm, sumI_map]
      have hpt : ∀ φ ∈ List.finRange (2 ^ n),
          walshSign (parityDot n (shift φ).val x) = -(walshSign (parityDot n φ.val x)) := by
        intro φ _
        dsimp only [shift]
        rw [parityDot_xor_left, parityDot_unitBit n k x hkn, hkbit, walshSign_xor]
        change walshSign (parityDot n φ.val x) * (-1) = -(walshSign (parityDot n φ.val x))
        omega
      calc S = sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot n (shift φ).val x)) (List.finRange (2 ^ n)) := h1
        _ = sumI (fun φ : Fin (2 ^ n) => -(walshSign (parityDot n φ.val x))) (List.finRange (2 ^ n)) := sumI_congr _ hpt
        _ = -S := sumI_neg _ _
    omega

/-- **Universal Walsh–Character Hyperplane Theorem (`walsh_character_hyperplane`, ALL `n ≥ 1`)**:
    For ANY linear subspace `U ⊆ F_2^{n+1}` with `2^n ∉ U`, there exists `φ ∈ F_2^n` such that
    `⟨(1, φ), u⟩ = 0` for every `u ∈ U`. Zero Gaussian elimination, zero matrix libraries! -/
theorem walsh_character_hyperplane (n : Nat) (U : Fin (2 ^ (n + 1)) → Bool)
    (hU0 : U ⟨0, pow2_pos' (n + 1)⟩ = true)
    (hUxor : ∀ u v : Fin (2 ^ (n + 1)), U u = true → U v = true →
      U ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ = true)
    (hnoTop : U ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩ = false) :
    ∃ φ : Fin (2 ^ n), ∀ u : Fin (2 ^ (n + 1)), U u = true →
      parityDot (n + 1) (2 ^ n ||| φ.val) u.val = false := by
  let Ulist : List (Fin (2 ^ (n + 1))) := (List.finRange (2 ^ (n + 1))).filter U
  have hUlist_nd : Ulist.Nodup := nodup_filter' U _ (List.nodup_finRange _)
  let S : Fin (2 ^ n) → Int := fun φ =>
    sumI (fun u => walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val)) Ulist
  have htot : sumI S (List.finRange (2 ^ n)) = (2 ^ n : Int) := by
    dsimp only [S]
    rw [sumI_swap]
    have hinner : ∀ u ∈ Ulist,
        sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val)) (List.finRange (2 ^ n)) =
          if u = ⟨0, pow2_pos' (n + 1)⟩ then (2 ^ n : Int) else 0 := by
      intro u hu
      have hUu : U u = true := (List.mem_filter.mp hu).2
      have hcongr : sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val)) (List.finRange (2 ^ n)) =
          walshSign (u.val.testBit n) *
            sumI (fun φ : Fin (2 ^ n) => walshSign (parityDot n φ.val (u.val % 2 ^ n))) (List.finRange (2 ^ n)) := by
        rw [← sumI_mul_left]
        apply sumI_congr
        intro φ _
        rw [parityDot_succ_lor_pow2 n φ.val u.val φ.isLt, walshSign_xor, Int.mul_comm]
      rw [hcongr, walsh_ortho_pow2 n (u.val % 2 ^ n) (Nat.mod_lt u.val (pow2_pos' n))]
      by_cases hmod : u.val % 2 ^ n = 0
      · simp only [hmod, ↓reduceIte]
        have hlt2 : u.val < 2 * 2 ^ n := by
          have h1 : u.val < 2 ^ (n + 1) := u.isLt
          have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hdiv : u.val / 2 ^ n = 0 ∨ u.val / 2 ^ n = 1 := by
          have hq : u.val / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
          cases hqv : u.val / 2 ^ n with
          | zero => exact Or.inl rfl
          | succ q =>
            cases q with
            | zero => exact Or.inr rfl
            | succ q' => rw [hqv] at hq; omega
        rcases hdiv with hq0 | hq1
        · have hu0 : u.val = 0 := by
            have hdm := Nat.div_add_mod u.val (2 ^ n)
            rw [hq0, Nat.mul_zero, hmod, Nat.add_zero] at hdm; exact hdm.symm
          have hueq : u = ⟨0, pow2_pos' (n + 1)⟩ := Fin.ext hu0
          subst hueq
          simp [walshSign]
        · exfalso
          have huTop : u.val = 2 ^ n := by
            have hdm := Nat.div_add_mod u.val (2 ^ n)
            rw [hq1, Nat.mul_one, hmod, Nat.add_zero] at hdm; exact hdm.symm
          have hueq : u = ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩ := Fin.ext huTop
          rw [hueq, hnoTop] at hUu; cases hUu
      · have hne0 : u ≠ ⟨0, pow2_pos' (n + 1)⟩ := fun heq => by
          rw [heq] at hmod; simp at hmod
        simp [hmod, hne0]
    rw [sumI_congr Ulist hinner]
    have h0in : (⟨0, pow2_pos' (n + 1)⟩ : Fin (2 ^ (n + 1))) ∈ Ulist :=
      List.mem_filter.mpr ⟨List.mem_finRange _, hU0⟩
    exact sumI_single_nonzero ⟨0, pow2_pos' (n + 1)⟩ (2 ^ n : Int) Ulist hUlist_nd h0in
  have hposTot : 0 < sumI S (List.finRange (2 ^ n)) := by
    rw [htot]
    have h1 : (0 : Int) < ((2 ^ n : Nat) : Int) := by have := pow2_pos' n; omega
    rwa [Int.natCast_pow] at h1
  obtain ⟨φ, _, hSpos⟩ := exists_pos_of_sumI_pos S (List.finRange (2 ^ n)) hposTot
  refine ⟨φ, fun u0 hUu0 => ?_⟩
  cases hb : parityDot (n + 1) (2 ^ n ||| φ.val) u0.val
  · rfl
  · exfalso
    let sh : Fin (2 ^ (n + 1)) → Fin (2 ^ (n + 1)) :=
      fun u => ⟨u.val ^^^ u0.val, Nat.xor_lt_two_pow u.isLt u0.isLt⟩
    have hinv : ∀ u, sh (sh u) = u := fun u => Fin.ext (xor_invol_right' u.val u0.val)
    have hinj : ∀ a b, sh a = sh b → a = b := fun a b h => by
      have := congrArg sh h; rw [hinv, hinv] at this; exact this
    have hperm : (Ulist.map sh).Perm Ulist := by
      rw [List.perm_ext_iff_of_nodup (nodup_map_inj' hinj _ hUlist_nd) hUlist_nd]
      intro y
      simp only [List.mem_map, Ulist, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨u, hUu, rfl⟩; exact hUxor u u0 hUu hUu0
      · intro hUy; exact ⟨sh y, hUxor y u0 hUy hUu0, hinv y⟩
    have hSneg : S φ = -(S φ) := by
      have h1 : S φ = sumI (fun u => walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) (sh u).val)) Ulist := by
        dsimp only [S]; rw [← sumI_perm _ hperm, sumI_map]
      have hpt : ∀ u ∈ Ulist,
          walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) (sh u).val) =
          -(walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val)) := by
        intro u _
        dsimp only [sh]
        rw [parityDot_xor_right, hb, walshSign_xor]
        change walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val) * (-1) =
               -(walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val))
        omega
      calc S φ = sumI (fun u => walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) (sh u).val)) Ulist := h1
        _ = sumI (fun u => -(walshSign (parityDot (n + 1) (2 ^ n ||| φ.val) u.val))) Ulist := sumI_congr _ hpt
        _ = -(S φ) := sumI_neg _ _
    omega

/-- Adding a generator `g` to an `F_2`-subspace `U ⊆ Fin (2^(n+1))`. -/
def addGen (n : Nat) (U : Fin (2 ^ (n + 1)) → Bool) (g : Nat) (hg : g < 2 ^ (n + 1)) :
    Fin (2 ^ (n + 1)) → Bool :=
  fun u => U u || U ⟨u.val ^^^ g, Nat.xor_lt_two_pow u.isLt hg⟩

private theorem addGen_subspace (n : Nat) (U : Fin (2 ^ (n + 1)) → Bool)
    (hU0 : U ⟨0, pow2_pos' (n + 1)⟩ = true)
    (hUxor : ∀ u v : Fin (2 ^ (n + 1)), U u = true → U v = true →
      U ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ = true)
    (g : Nat) (hg : g < 2 ^ (n + 1)) :
    addGen n U g hg ⟨0, pow2_pos' (n + 1)⟩ = true ∧
    (∀ u v : Fin (2 ^ (n + 1)), addGen n U g hg u = true → addGen n U g hg v = true →
      addGen n U g hg ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ = true) ∧
    (∀ u, U u = true → addGen n U g hg u = true) ∧
    addGen n U g hg ⟨g, hg⟩ = true := by
  refine ⟨by simp [addGen, hU0], ?_, fun u hu => by simp [addGen, hu], ?_⟩
  · intro u v hu hv
    simp only [addGen, Bool.or_eq_true] at hu hv ⊢
    rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
    · exact Or.inl (hUxor u v hu1 hv1)
    · refine Or.inr ?_
      have h := hUxor u ⟨v.val ^^^ g, Nat.xor_lt_two_pow v.isLt hg⟩ hu1 hv2
      have heq : (⟨u.val ^^^ (v.val ^^^ g), Nat.xor_lt_two_pow u.isLt (Nat.xor_lt_two_pow v.isLt hg)⟩ : Fin (2 ^ (n + 1))) =
                 ⟨(u.val ^^^ v.val) ^^^ g, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow u.isLt v.isLt) hg⟩ :=
        Fin.ext (xor_assoc' u.val v.val g).symm
      rw [← heq]; exact h
    · refine Or.inr ?_
      have h := hUxor ⟨u.val ^^^ g, Nat.xor_lt_two_pow u.isLt hg⟩ v hu2 hv1
      have heq : (⟨(u.val ^^^ g) ^^^ v.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow u.isLt hg) v.isLt⟩ : Fin (2 ^ (n + 1))) =
                 ⟨(u.val ^^^ v.val) ^^^ g, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow u.isLt v.isLt) hg⟩ :=
        Fin.ext (by dsimp only; rw [xor_assoc', Nat.xor_comm g v.val, ← xor_assoc'])
      rw [← heq]; exact h
    · refine Or.inl ?_
      have h := hUxor ⟨u.val ^^^ g, Nat.xor_lt_two_pow u.isLt hg⟩
                      ⟨v.val ^^^ g, Nat.xor_lt_two_pow v.isLt hg⟩ hu2 hv2
      have heq : (⟨(u.val ^^^ g) ^^^ (v.val ^^^ g),
                    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow u.isLt hg) (Nat.xor_lt_two_pow v.isLt hg)⟩ : Fin (2 ^ (n + 1))) =
                 ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ :=
        Fin.ext (by dsimp only; rw [xor_assoc', ← xor_assoc' g v.val g, Nat.xor_comm g v.val, xor_assoc' v.val g g, xor_self', Nat.xor_zero])
      rw [← heq]; exact h
  · simp only [addGen, Bool.or_eq_true]
    right
    have heq : (⟨g ^^^ g, Nat.xor_lt_two_pow hg hg⟩ : Fin (2 ^ (n + 1))) = ⟨0, pow2_pos' (n + 1)⟩ :=
      Fin.ext (xor_self' g)
    rw [heq]; exact hU0

/-- Build subspace `span(2^n ||| d : d ∈ ds)` together with a greedy linearly independent basis `B`. -/
def buildSpan (n : Nat) : List (Fin (2 ^ n)) → (Fin (2 ^ (n + 1)) → Bool) × List (Fin (2 ^ n))
  | [] => (fun u => u.val == 0, [])
  | d :: ds =>
    let (U, B) := buildSpan n ds
    let g := 2 ^ n ||| d.val
    let hg := lor_pow2_lt d.isLt
    if U ⟨g, hg⟩ then (U, B)
    else (addGen n U g hg, d :: B)

/-- XOR of `(2^n ||| b)` over elements of `B` selected by bitmask `m`. -/
def xorMaskLift (n : Nat) : List (Fin (2 ^ n)) → Nat → Nat
  | [], _ => 0
  | b :: bs, m =>
    (if m % 2 == 1 then (2 ^ n ||| b.val) else 0) ^^^ xorMaskLift n bs (m / 2)

theorem xorMaskLift_lt (n : Nat) : ∀ (B : List (Fin (2 ^ n))) (m : Nat),
    xorMaskLift n B m < 2 ^ (n + 1)
  | [], _ => pow2_pos' (n + 1)
  | b :: bs, m => by
    simp only [xorMaskLift]
    have h1 : (if m % 2 == 1 then 2 ^ n ||| b.val else 0) < 2 ^ (n + 1) := by
      split
      · exact lor_pow2_lt b.isLt
      · exact pow2_pos' (n + 1)
    exact Nat.xor_lt_two_pow h1 (xorMaskLift_lt n bs (m / 2))

private theorem xorMaskLift_zero (n : Nat) : ∀ (B : List (Fin (2 ^ n))),
    xorMaskLift n B 0 = 0
  | [] => rfl
  | _ :: bs => by simp [xorMaskLift, xorMaskLift_zero n bs]

theorem xorMaskLift_xor (n : Nat) : ∀ (B : List (Fin (2 ^ n))) (m1 m2 : Nat),
    xorMaskLift n B (m1 ^^^ m2) = xorMaskLift n B m1 ^^^ xorMaskLift n B m2
  | [], _, _ => by simp [xorMaskLift]
  | b :: bs, m1, m2 => by
    simp only [xorMaskLift]
    have hdiv : (m1 ^^^ m2) / 2 = m1 / 2 ^^^ m2 / 2 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_div_two, Nat.testBit_xor]
    rw [hdiv, xorMaskLift_xor n bs (m1 / 2) (m2 / 2)]
    have hmod : ((m1 ^^^ m2) % 2 == 1) = xor (m1 % 2 == 1) (m2 % 2 == 1) := by
      have h0 : ∀ x : Nat, (x % 2 == 1) = x.testBit 0 := fun x => by
        rw [Nat.testBit_zero]; rfl
      rw [h0, h0, h0, Nat.testBit_xor]
    rw [hmod]
    cases (m1 % 2 == 1) <;> cases (m2 % 2 == 1)
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      rw [← xor_assoc', Nat.xor_comm (2 ^ n ||| b.val) (xorMaskLift n bs (m1 / 2)), xor_assoc']
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, xor_assoc']
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      rw [xor_assoc', ← xor_assoc' (xorMaskLift n bs (m1 / 2)),
          Nat.xor_comm (xorMaskLift n bs (m1 / 2)) (2 ^ n ||| b.val),
          ← xor_assoc', ← xor_assoc', xor_self', Nat.zero_xor]

theorem buildSpan_invariants (n : Nat) (ds : List (Fin (2 ^ n))) :
    let (U, B) := buildSpan n ds
    U ⟨0, pow2_pos' (n + 1)⟩ = true ∧
    (∀ u v : Fin (2 ^ (n + 1)), U u = true → U v = true →
      U ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ = true) ∧
    (∀ d ∈ ds, U ⟨2 ^ n ||| d.val, lor_pow2_lt d.isLt⟩ = true) ∧
    (∀ b ∈ B, b ∈ ds) ∧
    (∀ u : Fin (2 ^ (n + 1)), U u = true ↔ ∃ m < 2 ^ B.length, xorMaskLift n B m = u.val) ∧
    (∀ m < 2 ^ B.length, xorMaskLift n B m = 0 → m = 0) := by
  induction ds with
  | nil =>
    refine ⟨by simp, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_, ?_⟩
    · intro u v hu hv
      simp only [beq_iff_eq] at hu hv ⊢; rw [hu, hv]; rfl
    · intro u; simp only [beq_iff_eq, List.length_nil, Nat.pow_zero]
      constructor
      · intro hu; exact ⟨0, by decide, by simpa [xorMaskLift] using hu.symm⟩
      · rintro ⟨m, hm, hxeq⟩; simp [xorMaskLift] at hxeq; exact hxeq.symm
    · intro m hm _; simp at hm; omega
  | cons d rest ih =>
    rcases ih with ⟨hU0, hUxor, hUmem, hBsub, hUspan, hBind⟩
    dsimp only [buildSpan]
    let g := 2 ^ n ||| d.val
    let hg := lor_pow2_lt d.isLt
    cases hUg : (buildSpan n rest).1 ⟨g, hg⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hAG := addGen_subspace n (buildSpan n rest).1 hU0 hUxor g hg
      refine ⟨hAG.1, hAG.2.1, ?_, ?_, ?_, ?_⟩
      · intro x hx
        cases List.mem_cons.mp hx with
        | inl hxd => subst hxd; exact hAG.2.2.2
        | inr hxr => exact hAG.2.2.1 _ (hUmem x hxr)
      · intro b hb
        cases List.mem_cons.mp hb with
        | inl hbd => subst hbd; exact List.mem_cons_self
        | inr hbr => exact List.mem_cons_of_mem d (hBsub b hbr)
      · intro u
        simp only [addGen, Bool.or_eq_true, List.length_cons, Nat.pow_succ]
        constructor
        · rintro (hu | hug)
          · obtain ⟨m, hm, hmeq⟩ := (hUspan u).mp hu
            refine ⟨2 * m, by omega, ?_⟩
            simp only [xorMaskLift, show (2 * m) % 2 = 0 by omega, show (2 * m) / 2 = m by omega]
            simp [hmeq]
          · obtain ⟨m, hm, hmeq⟩ := (hUspan ⟨u.val ^^^ g, Nat.xor_lt_two_pow u.isLt hg⟩).mp hug
            refine ⟨2 * m + 1, by omega, ?_⟩
            simp only [xorMaskLift, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega,
              beq_self_eq_true, ↓reduceIte, hmeq]
            change g ^^^ (u.val ^^^ g) = u.val
            rw [Nat.xor_comm u.val g, xor_invol_left']
        · rintro ⟨m, hm, hmeq⟩
          have hq : m / 2 < 2 ^ (buildSpan n rest).2.length := by omega
          by_cases hpar : m % 2 = 0
          · left; rw [hUspan u]
            refine ⟨m / 2, hq, ?_⟩
            simp only [xorMaskLift, hpar] at hmeq; simpa using hmeq
          · right
            have hmem : (buildSpan n rest).1 ⟨u.val ^^^ g, Nat.xor_lt_two_pow u.isLt hg⟩ = true := by
              rw [hUspan]
              refine ⟨m / 2, hq, ?_⟩
              have hp1 : m % 2 = 1 := by omega
              simp only [xorMaskLift, hp1, beq_self_eq_true, ↓reduceIte] at hmeq
              change xorMaskLift n (buildSpan n rest).2 (m / 2) = u.val ^^^ g
              rw [← hmeq, Nat.xor_comm g _, xor_invol_right']
            exact hmem
      · intro m hm hzero
        simp only [List.length_cons, Nat.pow_succ] at hm
        have hq : m / 2 < 2 ^ (buildSpan n rest).2.length := by omega
        by_cases hpar : m % 2 = 0
        · simp only [xorMaskLift, hpar] at hzero
          simp only [show (0 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor] at hzero
          have hmq0 := hBind (m / 2) hq hzero
          omega
        · exfalso
          have hp1 : m % 2 = 1 := by omega
          simp only [xorMaskLift, hp1, beq_self_eq_true, ↓reduceIte] at hzero
          have hgeq : xorMaskLift n (buildSpan n rest).2 (m / 2) = g := (xor_eq_zero_iff'.mp hzero).symm
          have hUtrue : (buildSpan n rest).1 ⟨g, hg⟩ = true := (hUspan ⟨g, hg⟩).mpr ⟨m / 2, hq, hgeq⟩
          rw [hUg] at hUtrue; cases hUtrue
    · simp only [↓reduceIte]
      refine ⟨hU0, hUxor, ?_, fun b hb => List.mem_cons_of_mem d (hBsub b hb), hUspan, hBind⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxd => subst hxd; exact hUg
      | inr hxr => exact hUmem x hxr

/-- **Universal Bipartite Dominance of Half-Cubes (`halfCube_hyperplane_dominated`, ALL `n ≥ 1`)**:
    Every half-cube `A ⊆ F_2^n` (`2 * |A| = 2^n`) admits `φ ∈ F_2^n` such that EVERY avoided
    direction `d ∈ A(A)` satisfies `parityDot n φ d = true`. -/
theorem halfCube_hyperplane_dominated {n : Nat} (A : Fin (2 ^ n) → Bool)
    (hcard : 2 * subsetCard A = 2 ^ n) :
    ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n), avoidsDir n A d = true →
      parityDot n φ.val d.val = true := by
  let ds := (List.finRange (2 ^ n)).filter (avoidsDir n A)
  have hinv := buildSpan_invariants n ds
  let U := (buildSpan n ds).1
  let B := (buildSpan n ds).2
  rcases hinv with ⟨hU0, hUxor, hUmem, hBsub, hUspan, _⟩
  have hflip : ∀ (L : List (Fin (2 ^ n))) (m : Nat),
      (∀ b ∈ L, avoidsDir n A b = true) →
      ∀ v : Fin (2 ^ n),
        A ⟨v.val ^^^ (xorMaskLift n L m % 2 ^ n),
           Nat.xor_lt_two_pow v.isLt (Nat.mod_lt _ (pow2_pos' n))⟩ =
          xor (A v) ((xorMaskLift n L m).testBit n) := by
    intro L; induction L with
    | nil =>
      intro m _ v
      simp [xorMaskLift]
    | cons b bs ih =>
      intro m hall v
      have hb : avoidsDir n A b = true := hall b List.mem_cons_self
      have hbs : ∀ x ∈ bs, avoidsDir n A x = true := fun x hx => hall x (List.mem_cons_of_mem b hx)
      have hrec := ih (m / 2) hbs
      by_cases hm : (m % 2 == 1) = true
      · have hxl : xorMaskLift n (b :: bs) m = (2 ^ n ||| b.val) ^^^ xorMaskLift n bs (m / 2) := by
          simp only [xorMaskLift, hm, ↓reduceIte]
        let y := xorMaskLift n bs (m / 2)
        have hmod : ((2 ^ n ||| b.val) ^^^ y) % 2 ^ n = b.val ^^^ (y % 2 ^ n) := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow]
          by_cases hi : i < n
          · simp only [hi, decide_true, Bool.true_and, testBit_lor_pow2_lt n b.val i hi]
          · simp only [hi, decide_false, Bool.false_and]
            rw [testBit_eq_false_of_lt_pow b.isLt (by omega)]; rfl
        have hbit : ((2 ^ n ||| b.val) ^^^ y).testBit n = !(y.testBit n) := by
          rw [Nat.testBit_xor, testBit_lor_pow2_self n b.val b.isLt]; cases y.testBit n <;> rfl
        let v1 : Fin (2 ^ n) := ⟨v.val ^^^ b.val, Nat.xor_lt_two_pow v.isLt b.isLt⟩
        have hv_eq : (⟨v.val ^^^ (xorMaskLift n (b :: bs) m % 2 ^ n),
                       Nat.xor_lt_two_pow v.isLt (Nat.mod_lt _ (pow2_pos' n))⟩ : Fin (2 ^ n)) =
                     ⟨v1.val ^^^ (y % 2 ^ n), Nat.xor_lt_two_pow v1.isLt (Nat.mod_lt _ (pow2_pos' n))⟩ := by
          apply Fin.ext; dsimp only [v1]; rw [hxl, hmod, xor_assoc']
        rw [hv_eq, hxl, hbit, hrec v1, avoidsDir_complement A hcard b hb v]
        cases A v <;> cases y.testBit n <;> rfl
      · have hmF : (m % 2 == 1) = false := Bool.eq_false_iff.mpr hm
        have hxl : xorMaskLift n (b :: bs) m = xorMaskLift n bs (m / 2) := by
          simp only [xorMaskLift, hmF, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
        have hv_eq : (⟨v.val ^^^ (xorMaskLift n (b :: bs) m % 2 ^ n),
                       Nat.xor_lt_two_pow v.isLt (Nat.mod_lt _ (pow2_pos' n))⟩ : Fin (2 ^ n)) =
                     ⟨v.val ^^^ (xorMaskLift n bs (m / 2) % 2 ^ n),
                       Nat.xor_lt_two_pow v.isLt (Nat.mod_lt _ (pow2_pos' n))⟩ := by
          apply Fin.ext; rw [hxl]
        rw [hv_eq, hxl]; exact hrec v
  have hnoTop : U ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩ = false := by
    cases htop : U ⟨2 ^ n, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)⟩
    · rfl
    · exfalso
      obtain ⟨m, _, hmeq⟩ := (hUspan _).mp htop
      have hBall : ∀ b ∈ B, avoidsDir n A b = true := fun b hb =>
        (List.mem_filter.mp (hBsub b hb)).2
      have hf := hflip B m hBall ⟨0, pow2_pos' n⟩
      have h0eq : (⟨(⟨0, pow2_pos' n⟩ : Fin (2 ^ n)).val ^^^ (xorMaskLift n B m % 2 ^ n),
                    Nat.xor_lt_two_pow (pow2_pos' n) (Nat.mod_lt _ (pow2_pos' n))⟩ : Fin (2 ^ n)) =
                  ⟨0, pow2_pos' n⟩ := by
        apply Fin.ext; change 0 ^^^ (xorMaskLift n B m % 2 ^ n) = 0
        rw [hmeq, Nat.mod_self, Nat.xor_zero]
      rw [h0eq, hmeq, testBit_pow2] at hf
      simp only [decide_true] at hf
      cases ha : A ⟨0, pow2_pos' n⟩ <;> rw [ha] at hf <;> cases hf
  obtain ⟨φ, hφ⟩ := walsh_character_hyperplane n U hU0 hUxor hnoTop
  refine ⟨φ, fun d hd => ?_⟩
  have hd_in : d ∈ ds := List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
  have hUd := hUmem d hd_in
  have hdot := hφ ⟨2 ^ n ||| d.val, lor_pow2_lt d.isLt⟩ hUd
  rw [parityDot_succ_lor_pow2 n φ.val (2 ^ n ||| d.val) φ.isLt,
      lor_pow2_mod n d.val d.isLt, testBit_lor_pow2_self n d.val d.isLt] at hdot
  cases hp : parityDot n φ.val d.val <;> rw [hp] at hdot <;> simp_all

/-! ## Section 3. Pure Algebraic Proof of the Clebsch Dichotomy on `F_2^4` -/

/-- Double-counting on `F_2^4`: if `F` avoids a triangle `{d1, d2, d1 ⊕ d2}` (all nonzero),
    then `4 * |F| ≤ 16`, so `|F| ≤ 4`. -/
private theorem card_le_4_of_triangle_f2_4 (F : Fin 16 → Bool) (d1 d2 : Fin 16)
    (h1 : avoidsDir 4 F d1 = true)
    (h2 : avoidsDir 4 F d2 = true)
    (h3 : avoidsDir 4 F ⟨d1.val ^^^ d2.val, xor_lt16 d1.isLt d2.isLt⟩ = true) :
    subsetCard F ≤ 4 := by
  let f0 : Fin 16 → Nat := fun x => if F x then 1 else 0
  let sh : Fin 16 → Fin 16 → Fin 16 :=
    fun d x => ⟨x.val ^^^ d.val, xor_lt16 x.isLt d.isLt⟩
  have hsh_sum : ∀ d : Fin 16, sumN (fun x => f0 (sh d x)) (List.finRange 16) = subsetCard F := by
    intro d
    have hinv : ∀ x, sh d (sh d x) = x := fun x => Fin.ext (xor_invol_right' x.val d.val)
    have hinj : ∀ a b, sh d a = sh d b → a = b := fun a b h => by
      have := congrArg (sh d) h; rw [hinv, hinv] at this; exact this
    have hperm : ((List.finRange 16).map (sh d)).Perm (List.finRange 16) :=
      (List.perm_ext_iff_of_nodup (nodup_map_inj' hinj _ (List.nodup_finRange 16)) (List.nodup_finRange 16)).mpr
        fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨sh d y, List.mem_finRange _, hinv y⟩⟩
    rw [← sumN_map f0 (sh d), sumN_perm f0 hperm, sumN_indicator_eq_filter_len F]
    rfl
  let d3 : Fin 16 := ⟨d1.val ^^^ d2.val, xor_lt16 d1.isLt d2.isLt⟩
  have hno : ∀ (d : Fin 16), avoidsDir 4 F d = true →
      ∀ x : Fin 16, ¬ (F x = true ∧ F (sh d x) = true) := by
    intro d hd x ⟨ha, hb⟩
    have hv := List.all_eq_true.mp hd x (List.mem_finRange x)
    simp [sh, ha, hb] at hv
  have hpt : ∀ x ∈ List.finRange 16,
      f0 x + f0 (sh d1 x) + f0 (sh d2 x) + f0 (sh d3 x) ≤ 1 := by
    intro x _
    have h01 := hno d1 h1 x
    have h02 := hno d2 h2 x
    have h03 := hno d3 h3 x
    have h12 : ¬ (F (sh d1 x) = true ∧ F (sh d2 x) = true) := by
      have h := hno d3 h3 (sh d1 x)
      have heq : sh d3 (sh d1 x) = sh d2 x := by
        apply Fin.ext; dsimp only [sh, d3]
        rw [xor_assoc', ← xor_assoc' d1.val d1.val d2.val, xor_self', Nat.zero_xor]
      rw [heq] at h; exact h
    have h13 : ¬ (F (sh d1 x) = true ∧ F (sh d3 x) = true) := by
      have h := hno d2 h2 (sh d1 x)
      have heq : sh d2 (sh d1 x) = sh d3 x := by
        apply Fin.ext; dsimp only [sh, d3]; rw [xor_assoc']
      rw [heq] at h; exact h
    have h23 : ¬ (F (sh d2 x) = true ∧ F (sh d3 x) = true) := by
      have h := hno d1 h1 (sh d2 x)
      have heq : sh d1 (sh d2 x) = sh d3 x := by
        apply Fin.ext; dsimp only [sh, d3]; rw [xor_assoc', Nat.xor_comm d2.val d1.val]
      rw [heq] at h; exact h
    dsimp only [f0]
    cases ha : F x <;> cases hb : F (sh d1 x) <;> cases hc : F (sh d2 x) <;> cases hd : F (sh d3 x) <;>
      simp_all
  have hsum := sumN_le _ (fun _ => 1) (List.finRange 16) hpt
  rw [sumN_add, sumN_add, sumN_add, sumN_const, List.length_finRange, Nat.mul_one,
      sumN_indicator_eq_filter_len F, hsh_sum d1, hsh_sum d2, hsh_sum d3] at hsum
  change subsetCard F + subsetCard F + subsetCard F + subsetCard F ≤ 16 at hsum
  omega

/-- Pure 16-branch proof that the Folded 5-Cube / Clebsch graph `Cay(F_2^4, {1, 2, 4, 8, 15})`
    has independence number `α(Clebsch) ≤ 5` (zero 65,536-subset enumeration!). -/
theorem clebsch_indep_le_5 (F : Fin 16 → Bool)
    (h1 : avoidsDir 4 F ⟨1, by decide⟩ = true)
    (h2 : avoidsDir 4 F ⟨2, by decide⟩ = true)
    (h4 : avoidsDir 4 F ⟨4, by decide⟩ = true)
    (h8 : avoidsDir 4 F ⟨8, by decide⟩ = true)
    (h15 : avoidsDir 4 F ⟨15, by decide⟩ = true) :
    subsetCard F ≤ 5 := by
  by_cases hempty : subsetCard F = 0
  · omega
  · have hex0 : ∃ x0 : Fin 16, F x0 = true := by
      cases hf : (List.finRange 16).filter F with
      | nil => exfalso; apply hempty; unfold subsetCard; rw [hf]; rfl
      | cons x0 _ =>
        exact ⟨x0, (List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)).2⟩
    obtain ⟨x0, hx0⟩ := hex0
    let G : Fin 16 → Bool := fun v => F ⟨v.val ^^^ x0.val, xor_lt16 v.isLt x0.isLt⟩
    have hGcard : subsetCard G = subsetCard F := by
      let sh : Fin 16 → Fin 16 := fun v => ⟨v.val ^^^ x0.val, xor_lt16 v.isLt x0.isLt⟩
      have hinv : ∀ v, sh (sh v) = v := fun v => Fin.ext (xor_invol_right' v.val x0.val)
      have hinj : ∀ a b, sh a = sh b → a = b := fun a b h => by
        have := congrArg sh h; rw [hinv, hinv] at this; exact this
      have hperm : ((List.finRange 16).map sh).Perm (List.finRange 16) :=
        (List.perm_ext_iff_of_nodup (nodup_map_inj' hinj _ (List.nodup_finRange 16)) (List.nodup_finRange 16)).mpr
          fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨sh y, List.mem_finRange _, hinv y⟩⟩
      have hlen := (hperm.filter F).length_eq
      rw [List.filter_map, List.length_map] at hlen; exact hlen
    have hG_av : ∀ d : Fin 16, avoidsDir 4 F d = true →
        ∀ v : Fin 16, ¬ (G v = true ∧ G ⟨v.val ^^^ d.val, xor_lt16 v.isLt d.isLt⟩ = true) := by
      intro d hd v ⟨ha, hb⟩
      let u : Fin 16 := ⟨v.val ^^^ x0.val, xor_lt16 v.isLt x0.isLt⟩
      have hv := List.all_eq_true.mp hd u (List.mem_finRange u)
      have heq : (⟨(v.val ^^^ d.val) ^^^ x0.val, xor_lt16 (xor_lt16 v.isLt d.isLt) x0.isLt⟩ : Fin 16) =
                 ⟨u.val ^^^ d.val, xor_lt16 u.isLt d.isLt⟩ := by
        apply Fin.ext; dsimp only [u]; rw [xor_assoc', Nat.xor_comm d.val x0.val, ← xor_assoc']
      dsimp only [G] at ha hb
      rw [heq] at hb
      simp [u, ha, hb] at hv
    have g0 : G ⟨0, by decide⟩ = true := by
      dsimp only [G]; simpa [Nat.zero_xor] using hx0
    have edge : ∀ (a b : Fin 16),
        ((a.val ^^^ b.val) = 1 ∨ (a.val ^^^ b.val) = 2 ∨ (a.val ^^^ b.val) = 4 ∨
         (a.val ^^^ b.val) = 8 ∨ (a.val ^^^ b.val) = 15) →
        ¬ (G a = true ∧ G b = true) := by
      intro a b hdiff
      have hstep : ∀ d : Fin 16, avoidsDir 4 F d = true → a.val ^^^ b.val = d.val → ¬ (G a = true ∧ G b = true) := by
        intro d hd heq
        have hb : b = ⟨a.val ^^^ d.val, xor_lt16 a.isLt d.isLt⟩ := by
          apply Fin.ext; change b.val = a.val ^^^ d.val; rw [← heq, xor_invol_left']
        rw [hb]; exact hG_av d hd a
      rcases hdiff with h | h | h | h | h
      · exact hstep ⟨1, by decide⟩ h1 h
      · exact hstep ⟨2, by decide⟩ h2 h
      · exact hstep ⟨4, by decide⟩ h4 h
      · exact hstep ⟨8, by decide⟩ h8 h
      · exact hstep ⟨15, by decide⟩ h15 h
    have g1 : G ⟨1, by decide⟩ = false := by
      cases hb : G ⟨1, by decide⟩
      · rfl
      · exact absurd ⟨g0, hb⟩ (edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
    have g2 : G ⟨2, by decide⟩ = false := by
      cases hb : G ⟨2, by decide⟩
      · rfl
      · exact absurd ⟨g0, hb⟩ (edge ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
    have g4 : G ⟨4, by decide⟩ = false := by
      cases hb : G ⟨4, by decide⟩
      · rfl
      · exact absurd ⟨g0, hb⟩ (edge ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide))
    have g8 : G ⟨8, by decide⟩ = false := by
      cases hb : G ⟨8, by decide⟩
      · rfl
      · exact absurd ⟨g0, hb⟩ (edge ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide))
    have g15 : G ⟨15, by decide⟩ = false := by
      cases hb : G ⟨15, by decide⟩
      · rfl
      · exact absurd ⟨g0, hb⟩ (edge ⟨0, by decide⟩ ⟨15, by decide⟩ (by decide))
    have e3_12 := edge ⟨3, by decide⟩ ⟨12, by decide⟩ (by decide)
    have e5_10 := edge ⟨5, by decide⟩ ⟨10, by decide⟩ (by decide)
    have e6_9  := edge ⟨6, by decide⟩ ⟨9, by decide⟩ (by decide)
    have e7_3  := edge ⟨7, by decide⟩ ⟨3, by decide⟩ (by decide)
    have e7_5  := edge ⟨7, by decide⟩ ⟨5, by decide⟩ (by decide)
    have e7_6  := edge ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)
    have e11_3 := edge ⟨11, by decide⟩ ⟨3, by decide⟩ (by decide)
    have e11_9 := edge ⟨11, by decide⟩ ⟨9, by decide⟩ (by decide)
    have e11_10 := edge ⟨11, by decide⟩ ⟨10, by decide⟩ (by decide)
    have e13_5 := edge ⟨13, by decide⟩ ⟨5, by decide⟩ (by decide)
    have e13_9 := edge ⟨13, by decide⟩ ⟨9, by decide⟩ (by decide)
    have e13_12 := edge ⟨13, by decide⟩ ⟨12, by decide⟩ (by decide)
    have e14_6 := edge ⟨14, by decide⟩ ⟨6, by decide⟩ (by decide)
    have e14_10 := edge ⟨14, by decide⟩ ⟨10, by decide⟩ (by decide)
    have e14_12 := edge ⟨14, by decide⟩ ⟨12, by decide⟩ (by decide)
    have b2n_le : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    have pair_le : ∀ a b : Bool, ¬ (a = true ∧ b = true) →
        (if a then 1 else 0) + (if b then 1 else 0) ≤ 1 := fun a b h => by
      cases a <;> cases b <;> simp_all
    have p3_12 := pair_le _ _ e3_12
    have p5_10 := pair_le _ _ e5_10
    have p6_9  := pair_le _ _ e6_9
    have hcard_eq : subsetCard G =
        (if G ⟨0, by decide⟩ then 1 else 0) + (if G ⟨1, by decide⟩ then 1 else 0) +
        (if G ⟨2, by decide⟩ then 1 else 0) + (if G ⟨3, by decide⟩ then 1 else 0) +
        (if G ⟨4, by decide⟩ then 1 else 0) + (if G ⟨5, by decide⟩ then 1 else 0) +
        (if G ⟨6, by decide⟩ then 1 else 0) + (if G ⟨7, by decide⟩ then 1 else 0) +
        (if G ⟨8, by decide⟩ then 1 else 0) + (if G ⟨9, by decide⟩ then 1 else 0) +
        (if G ⟨10, by decide⟩ then 1 else 0) + (if G ⟨11, by decide⟩ then 1 else 0) +
        (if G ⟨12, by decide⟩ then 1 else 0) + (if G ⟨13, by decide⟩ then 1 else 0) +
        (if G ⟨14, by decide⟩ then 1 else 0) + (if G ⟨15, by decide⟩ then 1 else 0) := by
      unfold subsetCard
      rw [← sumN_indicator_eq_filter_len G (List.finRange 16)]
      have hfin : List.finRange 16 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
           ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
           ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩,
           ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] := by decide
      rw [hfin]; simp only [sumN]; omega
    rw [← hGcard, hcard_eq, g0, g1, g2, g4, g8, g15]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    have h3_le := b2n_le (G ⟨3, by decide⟩)
    have h5_le := b2n_le (G ⟨5, by decide⟩)
    have h6_le := b2n_le (G ⟨6, by decide⟩)
    have h9_le := b2n_le (G ⟨9, by decide⟩)
    have h10_le := b2n_le (G ⟨10, by decide⟩)
    have h12_le := b2n_le (G ⟨12, by decide⟩)
    have eF : ∀ {x y : Fin 16}, ¬ (G x = true ∧ G y = true) → G x = true → G y = false :=
      fun {x y} h hx => by cases hy : G y; rfl; exact absurd ⟨hx, hy⟩ h
    cases h7 : G ⟨7, by decide⟩ <;> cases h11 : G ⟨11, by decide⟩ <;>
      cases h13 : G ⟨13, by decide⟩ <;> cases h14 : G ⟨14, by decide⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e14_6 h14, eF e14_10 h14, eF e14_12 h14, eF e13_5 h13, eF e13_9 h13, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e11_3 h11, eF e11_9 h11, eF e11_10 h11, eF e14_6 h14, eF e14_12 h14, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e11_3 h11, eF e11_9 h11, eF e11_10 h11, eF e13_5 h13, eF e13_12 h13, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e11_3 h11, eF e13_5 h13, eF e14_6 h14, eF e11_9 h11, eF e11_10 h11, eF e14_12 h14, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e14_10 h14, eF e14_12 h14, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e13_9 h13, eF e13_12 h13, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e13_9 h13, eF e14_10 h14, eF e14_12 h14, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e11_9 h11, eF e11_10 h11, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e11_9 h11, eF e11_10 h11, eF e14_12 h14, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e11_9 h11, eF e11_10 h11, eF e13_12 h13, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [eF e7_3 h7, eF e7_5 h7, eF e7_6 h7, eF e11_9 h11, eF e11_10 h11, eF e14_12 h14, Bool.false_eq_true, ↓reduceIte]; omega

/-- Linear map `F_2^4 → F_2^4` given by four column images `(v0, v1, v2, v3)`. -/
def linMap4 (v0 v1 v2 v3 : Fin 16) (x : Fin 16) : Fin 16 :=
  let a0 := if x.val.testBit 0 then v0.val else 0
  let a1 := if x.val.testBit 1 then v1.val else 0
  let a2 := if x.val.testBit 2 then v2.val else 0
  let a3 := if x.val.testBit 3 then v3.val else 0
  ⟨a0 ^^^ a1 ^^^ a2 ^^^ a3, by
    have h0 : a0 < 16 := by dsimp [a0]; split; exact v0.isLt; decide
    have h1 : a1 < 16 := by dsimp [a1]; split; exact v1.isLt; decide
    have h2 : a2 < 16 := by dsimp [a2]; split; exact v2.isLt; decide
    have h3 : a3 < 16 := by dsimp [a3]; split; exact v3.isLt; decide
    exact xor_lt16 (xor_lt16 (xor_lt16 h0 h1) h2) h3⟩

/-- Transpose linear map `T^T : F_2^4 → F_2^4` satisfying `⟨T^T φ, x⟩ = ⟨φ, T x⟩`. -/
def linMap4T (v0 v1 v2 v3 : Fin 16) (φ : Fin 16) : Fin 16 :=
  ⟨bitMask (fun i =>
    if i == 0 then parityDot 4 φ.val v0.val
    else if i == 1 then parityDot 4 φ.val v1.val
    else if i == 2 then parityDot 4 φ.val v2.val
    else parityDot 4 φ.val v3.val) 4, bitMask_lt _ 4⟩

private theorem linMap4_xor (v0 v1 v2 v3 x y : Fin 16) :
    (linMap4 v0 v1 v2 v3 ⟨x.val ^^^ y.val, xor_lt16 x.isLt y.isLt⟩).val =
      (linMap4 v0 v1 v2 v3 x).val ^^^ (linMap4 v0 v1 v2 v3 y).val := by
  dsimp only [linMap4]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  have hbit : ∀ (bx by' bv : Bool),
      (if xor bx by' then bv else false) = xor (if bx then bv else false) (if by' then bv else false) := by
    decide
  have hite : ∀ (b : Bool) (v : Nat), (if b then v else 0).testBit i = if b then v.testBit i else false := by
    intro b v; cases b <;> simp
  simp only [hite, hbit]
  have h4 : ∀ a b c d e f g h : Bool,
      xor (xor (xor (xor a e) (xor b f)) (xor c g)) (xor d h) =
      xor (xor (xor (xor a b) c) d) (xor (xor (xor e f) g) h) := by decide
  exact h4 _ _ _ _ _ _ _ _

private theorem linMap4_adjoint (v0 v1 v2 v3 φ x : Fin 16) :
    parityDot 4 (linMap4T v0 v1 v2 v3 φ).val x.val =
      parityDot 4 φ.val (linMap4 v0 v1 v2 v3 x).val := by
  dsimp only [linMap4T, linMap4]
  have h0 : parityDot 4 φ.val (if x.val.testBit 0 = true then v0.val else 0) =
            (parityDot 4 φ.val v0.val && x.val.testBit 0) := by
    cases x.val.testBit 0 <;> simp [parityDot_zero_right]
  have h1 : parityDot 4 φ.val (if x.val.testBit 1 = true then v1.val else 0) =
            (parityDot 4 φ.val v1.val && x.val.testBit 1) := by
    cases x.val.testBit 1 <;> simp [parityDot_zero_right]
  have h2 : parityDot 4 φ.val (if x.val.testBit 2 = true then v2.val else 0) =
            (parityDot 4 φ.val v2.val && x.val.testBit 2) := by
    cases x.val.testBit 2 <;> simp [parityDot_zero_right]
  have h3 : parityDot 4 φ.val (if x.val.testBit 3 = true then v3.val else 0) =
            (parityDot 4 φ.val v3.val && x.val.testBit 3) := by
    cases x.val.testBit 3 <;> simp [parityDot_zero_right]
  rw [parityDot_xor_right, parityDot_xor_right, parityDot_xor_right, h0, h1, h2, h3]
  simp only [parityDot, bitMask_testBit, show 0 < 4 by decide, show 1 < 4 by decide,
    show 2 < 4 by decide, show 3 < 4 by decide, ↓reduceIte, beq_self_eq_true,
    show (1 == 0) = false by rfl, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
    show (3 == 0) = false by rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
    Bool.false_eq_true, Bool.false_xor]

private theorem linMap4_inj_of_ker {v0 v1 v2 v3 : Fin 16}
    (hker : ∀ x : Fin 16, (linMap4 v0 v1 v2 v3 x).val = 0 → x.val = 0) :
    ∀ x y : Fin 16, linMap4 v0 v1 v2 v3 x = linMap4 v0 v1 v2 v3 y → x = y := by
  intro x y hxy
  have h0 : (linMap4 v0 v1 v2 v3 ⟨x.val ^^^ y.val, xor_lt16 x.isLt y.isLt⟩).val = 0 := by
    rw [linMap4_xor, congrArg Fin.val hxy, xor_self']
  exact Fin.ext (xor_eq_zero_iff'.mp (hker _ h0))

private theorem linMap4_perm_fin16 {v0 v1 v2 v3 : Fin 16}
    (hinj : ∀ x y : Fin 16, linMap4 v0 v1 v2 v3 x = linMap4 v0 v1 v2 v3 y → x = y) :
    ((List.finRange 16).map (linMap4 v0 v1 v2 v3)).Perm (List.finRange 16) := by
  have hnd := nodup_map_inj' hinj (List.finRange 16) (List.nodup_finRange 16)
  have hsub : (List.finRange 16).map (linMap4 v0 v1 v2 v3) ⊆ List.finRange 16 :=
    fun _ _ => List.mem_finRange _
  -- Every element of Fin 16 is hit because a nodup list of length 16 inside finRange 16 covers all 16
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange 16)]
  intro y
  constructor
  · intro _; exact List.mem_finRange y
  · intro _
    apply Classical.byContradiction
    intro hnot
    have hsub' : (List.finRange 16).map (linMap4 v0 v1 v2 v3) ⊆ (List.finRange 16).filter (fun z => decide (z ≠ y)) := by
      intro z hz
      exact List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (fun heq => hnot (heq ▸ hz))⟩
    have hle := hnd.length_le_of_subset hsub'
    rw [List.length_map, List.length_finRange] at hle
    have hrem : ((List.finRange 16).filter (fun z => decide (z ≠ y))).length + 1 = 16 := by
      have hsp := sumN_filter_split (fun _ => 1) (fun z => decide (z ≠ y)) (List.finRange 16)
      rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
      have h1 : ((List.finRange 16).filter (fun z => !(decide (z ≠ y)))).length = 1 := by
        have hp : ((List.finRange 16).filter (fun z => !(decide (z ≠ y)))).Perm [y] :=
          (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange 16))
            (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun z => by
            simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
            by_cases h : z = y <;> simp [h]
        exact hp.length_eq
      omega
    omega

/-- Extract elements of `B` whose mask bits are 1. -/
private def selectByMask : List (Fin 16) → Nat → List (Fin 16)
  | [], _ => []
  | b :: bs, m => if m % 2 == 1 then b :: selectByMask bs (m / 2) else selectByMask bs (m / 2)

private theorem selectByMask_props (B : List (Fin 16)) (m : Nat) :
    (∀ x ∈ selectByMask B m, x ∈ B) ∧
    (selectByMask B m).length ≤ B.length ∧
    ((selectByMask B m).foldl (fun acc b => acc ^^^ (16 ||| b.val)) 0 = xorMaskLift 4 B m) ∧
    (∀ k < 2 ^ (selectByMask B m).length,
      ∃ m' < 2 ^ B.length, (k ≠ 0 → m' ≠ 0) ∧
        xorMaskLift 4 (selectByMask B m) k = xorMaskLift 4 B m') := by
  induction B generalizing m with
  | nil =>
    refine ⟨(fun _ h => by cases h), Nat.le_refl 0, rfl, ?_⟩
    intro k hk; simp [selectByMask] at hk; refine ⟨0, by decide, fun h => absurd (by omega) h, ?_⟩
    simp [selectByMask, xorMaskLift]
  | cons b bs ih =>
    rcases ih (m / 2) with ⟨hsub, hlen, hfold, hinj⟩
    have hfold_acc : ∀ (l : List (Fin 16)) (init : Nat),
        l.foldl (fun acc x => acc ^^^ (16 ||| x.val)) init =
        init ^^^ l.foldl (fun acc x => acc ^^^ (16 ||| x.val)) 0 := by
      intro l; induction l with
      | nil => intro init; simp
      | cons u us ihu =>
        intro init
        simp only [List.foldl_cons, Nat.zero_xor]
        rw [ihu (init ^^^ (16 ||| u.val)), ihu (16 ||| u.val), xor_assoc']
    dsimp only [selectByMask]
    cases hm : (m % 2 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => List.mem_cons_of_mem b (hsub x hx), by simp; omega, ?_, ?_⟩
      · simp only [xorMaskLift, hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]; exact hfold
      · intro k hk
        obtain ⟨m', hm', hne, hxeq⟩ := hinj k hk
        refine ⟨2 * m', by simp [Nat.pow_succ]; omega, fun hk0 => by have := hne hk0; omega, ?_⟩
        simp only [xorMaskLift, show (2 * m') % 2 = 0 by omega, show (2 * m') / 2 = m' by omega]
        simp [hxeq]
    · simp only [↓reduceIte]
      refine ⟨fun x hx => by
        cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self
        | inr h => exact List.mem_cons_of_mem b (hsub x h),
        by simp; omega, ?_, ?_⟩
      · simp only [List.foldl_cons, Nat.zero_xor, xorMaskLift, hm, ↓reduceIte]
        rw [hfold_acc, hfold]
      · intro k hk
        simp only [List.length_cons, Nat.pow_succ] at hk
        obtain ⟨m', hm', hne, hxeq⟩ := hinj (k / 2) (by omega)
        by_cases hk0 : k % 2 = 0
        · refine ⟨2 * m', by simp [Nat.pow_succ]; omega, fun hkn0 => by
            have hkdiv : k / 2 ≠ 0 := by omega
            have := hne hkdiv; omega, ?_⟩
          simp only [xorMaskLift, hk0, show (2 * m') % 2 = 0 by omega, show (2 * m') / 2 = m' by omega]
          simp [hxeq]
        · have hk1 : k % 2 = 1 := by omega
          refine ⟨2 * m' + 1, by simp [Nat.pow_succ]; omega, fun _ => by omega, ?_⟩
          simp only [xorMaskLift, hk1, show (2 * m' + 1) % 2 = 1 by omega,
            show (2 * m' + 1) / 2 = m' by omega, beq_self_eq_true, ↓reduceIte, hxeq]

private theorem foldl_lift16_bit4 : ∀ l : List (Fin 16),
    (l.foldl (fun acc (b : Fin 16) => acc ^^^ (16 ||| b.val)) 0).testBit 4 = (l.length % 2 == 1) := by
  intro l
  have haux : ∀ (xs : List (Fin 16)) (init : Nat),
      (xs.foldl (fun acc (b : Fin 16) => acc ^^^ (16 ||| b.val)) init).testBit 4 =
        xor (init.testBit 4) (xs.length % 2 == 1) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, Nat.testBit_xor, testBit_lor_pow2_self 4 x.val x.isLt]
      cases init.testBit 4 <;> cases hpar : (xs.length % 2 == 1)
      · have h0 : xs.length % 2 = 0 := by
          have : ¬ (xs.length % 2 = 1) := fun h => by simp [h] at hpar
          omega
        simp [show (xs.length + 1) % 2 = 1 by omega]
      · have h1 : xs.length % 2 = 1 := by simpa using hpar
        simp [show (xs.length + 1) % 2 = 0 by omega]
      · have h0 : xs.length % 2 = 0 := by
          have : ¬ (xs.length % 2 = 1) := fun h => by simp [h] at hpar
          omega
        simp [show (xs.length + 1) % 2 = 1 by omega]
      · have h1 : xs.length % 2 = 1 := by simpa using hpar
        simp [show (xs.length + 1) % 2 = 0 by omega]
  simpa using haux l 0

private theorem foldl_lift16_mod16 : ∀ l : List (Fin 16),
    (l.foldl (fun acc b => acc ^^^ (16 ||| b.val)) 0) % 16 =
    l.foldl (fun acc b => acc ^^^ b.val) 0 := by
  intro l
  have haux : ∀ (xs : List (Fin 16)) (init : Nat),
      (xs.foldl (fun acc b => acc ^^^ (16 ||| b.val)) init) % 16 =
      xs.foldl (fun acc b => acc ^^^ b.val) (init % 16) := by
    intro xs; induction xs with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      apply Nat.eq_of_testBit_eq; intro i
      change ((init ^^^ (16 ||| x.val)) % 2 ^ 4).testBit i = (init % 2 ^ 4 ^^^ x.val).testBit i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow]
      by_cases hi : i < 4
      · simp only [hi, decide_true, Bool.true_and, testBit_lor_pow2_lt 4 x.val i hi]
      · have hxb : x.val.testBit i = false := testBit_eq_false_of_lt_pow (n := 4) (x := x.val) (i := i) x.isLt (by omega)
        simp only [hi, decide_false, Bool.false_and, hxb, Bool.false_xor]
  simpa using haux l 0

/-- **Clebsch Dichotomy Theorem on `F_2^4` (`clebsch_dichotomy_f2_4`)**:
    For EVERY subset `F ⊆ F_2^4` with `|F| ≥ 6`, there exists a nonzero linear functional
    `φ ∈ F_2^4 \ {0}` such that `⟨φ, d⟩ = 1` for EVERY avoided direction `d ∈ A(F)`!
    (Sharp: the Folded 5-Cube / Clebsch graph has `α(Clebsch) = 5`.) -/
theorem clebsch_dichotomy_f2_4 (F : Fin 16 → Bool) (hcard : 6 ≤ subsetCard F) :
    ∃ φ : Fin 16, φ.val ≠ 0 ∧ ∀ d : Fin 16, avoidsDir 4 F d = true →
      parityDot 4 φ.val d.val = true := by
  let ds := (List.finRange 16).filter (avoidsDir 4 F)
  have hds_def : ds = (List.finRange 16).filter (avoidsDir 4 F) := rfl
  cases hds : ds with
  | nil =>
    refine ⟨⟨1, by decide⟩, by decide, fun d hd => ?_⟩
    have hm : d ∈ ds := List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
    rw [hds] at hm; cases hm
  | cons d0 _ =>
    have hd0_av : avoidsDir 4 F d0 = true := by
      have hm : d0 ∈ (List.finRange 16).filter (avoidsDir 4 F) := by rw [← hds_def, hds]; exact List.mem_cons_self
      exact (List.mem_filter.mp hm).2
    have hinv := buildSpan_invariants 4 ds
    let U := (buildSpan 4 ds).1
    let B := (buildSpan 4 ds).2
    rcases hinv with ⟨hU0, hUxor, hUmem, hBsub, hUspan, hBind⟩
    -- First show `B.length ≤ 5` by finite_pigeonhole into `Fin 32`
    have hBlen : B.length ≤ 5 := by
      apply Classical.byContradiction; intro hgt
      have hlt : 32 < 2 ^ B.length := by
        have h6 : 6 ≤ B.length := by omega
        have hpow := Nat.pow_le_pow_right (n := 2) (by decide) h6
        exact Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) hpow
      let f : Fin (2 ^ B.length) → Fin 32 := fun m => ⟨xorMaskLift 4 B m.val, xorMaskLift_lt 4 B m.val⟩
      obtain ⟨m1, m2, hne, hfeq⟩ := finite_pigeonhole hlt f
      have h0 : xorMaskLift 4 B (m1.val ^^^ m2.val) = 0 := by
        have hfeqV : xorMaskLift 4 B m1.val = xorMaskLift 4 B m2.val := congrArg Fin.val hfeq
        rw [xorMaskLift_xor, hfeqV, xor_self']
      have hm12 := hBind (m1.val ^^^ m2.val) (Nat.xor_lt_two_pow m1.isLt m2.isLt) h0
      exact hne (Fin.ext (xor_eq_zero_iff'.mp hm12))
    cases htop : U ⟨16, by decide⟩
    · obtain ⟨φ, hφ⟩ := walsh_character_hyperplane 4 U hU0 hUxor htop
      have hall : ∀ d : Fin 16, avoidsDir 4 F d = true → parityDot 4 φ.val d.val = true := by
        intro d hd
        have hd_in : d ∈ ds := List.mem_filter.mpr ⟨List.mem_finRange d, hd⟩
        have hdot := hφ ⟨16 ||| d.val, lor_pow2_lt (n := 4) d.isLt⟩ (hUmem d hd_in)
        rw [parityDot_succ_lor_pow2 4 φ.val (16 ||| d.val) φ.isLt,
            lor_pow2_mod 4 d.val d.isLt, testBit_lor_pow2_self 4 d.val d.isLt] at hdot
        cases hp : parityDot 4 φ.val d.val <;> rw [hp] at hdot <;> simp_all
      have hφne0 : φ.val ≠ 0 := by
        intro h0
        have := hall d0 hd0_av
        rw [h0, parityDot_zero_left] at this; cases this
      exact ⟨φ, hφne0, hall⟩
    · exfalso
      obtain ⟨m, hm, hmeq⟩ := (hUspan ⟨16, by decide⟩).mp htop
      let C := selectByMask B m
      have hCprops := selectByMask_props B m
      rcases hCprops with ⟨hCsub, hClen, hCfold, hCinj⟩
      have hCav : ∀ d ∈ C, avoidsDir 4 F d = true := fun d hd =>
        (List.mem_filter.mp (hBsub d (hCsub d hd))).2
      have hCind : ∀ k < 2 ^ C.length, xorMaskLift 4 C k = 0 → k = 0 := by
        intro k hk hzk
        obtain ⟨m', hm', hne, hxeq⟩ := hCinj k hk
        apply Classical.byContradiction; intro hk0
        have hm'0 := hBind m' hm' (hxeq.symm.trans hzk)
        exact hne hk0 hm'0
      have hCbit4 := foldl_lift16_bit4 C
      rw [hCfold, hmeq] at hCbit4
      have hCodd : C.length % 2 = 1 := by
        have ht : (16 : Nat).testBit 4 = true := by decide
        rw [ht] at hCbit4; simpa using hCbit4.symm
      have hCxor0 : C.foldl (fun acc b => acc ^^^ b.val) 0 = 0 := by
        rw [← foldl_lift16_mod16, hCfold, hmeq]; rfl
      have hClen5 : C.length ≤ 5 := Nat.le_trans hClen hBlen
      have hCcases : C.length = 1 ∨ C.length = 3 ∨ C.length = 5 := by omega
      rcases hCcases with h1 | h3 | h5
      · -- Length 1: C = [d1] with d1 = 0, contradicting |F| ≥ 6 > 0
        cases hCe : C with
        | nil => rw [hCe] at h1; cases h1
        | cons d1 rest =>
          cases rest with
          | cons _ _ => rw [hCe] at h1; simp at h1
          | nil =>
            rw [hCe] at hCxor0
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
            have hd1_av : avoidsDir 4 F d1 = true := hCav d1 (by rw [hCe]; exact List.mem_cons_self)
            have hd1_0 : d1 = ⟨0, by decide⟩ := Fin.ext hCxor0
            rw [hd1_0] at hd1_av
            have hF0 : ∀ v : Fin 16, F v = false := by
              intro v
              have hv := List.all_eq_true.mp hd1_av v (List.mem_finRange v)
              have hzv : (⟨v.val ^^^ 0, xor_lt16 v.isLt (by decide)⟩ : Fin 16) = v := Fin.ext (Nat.xor_zero v.val)
              rw [hzv] at hv; cases hb : F v <;> simp_all
            have hcard0 : subsetCard F = 0 := by
              unfold subsetCard
              have hfil : (List.finRange 16).filter F = [] := by
                rw [List.filter_eq_nil_iff]; intro x _; rw [hF0 x]; decide
              rw [hfil]; rfl
            omega
      · -- Length 3: C = [d1, d2, d3] with d3 = d1 ⊕ d2, forcing |F| ≤ 4 < 6
        cases hCe : C with
        | nil => rw [hCe] at h3; cases h3
        | cons d1 r1 =>
          cases r1 with
          | nil => rw [hCe] at h3; simp at h3
          | cons d2 r2 =>
            cases r2 with
            | nil => rw [hCe] at h3; simp at h3
            | cons d3 r3 =>
              cases r3 with
              | cons _ _ => rw [hCe] at h3; simp at h3
              | nil =>
                rw [hCe] at hCxor0
                simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
                have hd3_eq : d3 = ⟨d1.val ^^^ d2.val, xor_lt16 d1.isLt d2.isLt⟩ :=
                  Fin.ext (xor_eq_zero_iff'.mp hCxor0).symm
                have ha1 : avoidsDir 4 F d1 = true := hCav d1 (by rw [hCe]; simp)
                have ha2 : avoidsDir 4 F d2 = true := hCav d2 (by rw [hCe]; simp)
                have ha3 : avoidsDir 4 F ⟨d1.val ^^^ d2.val, xor_lt16 d1.isLt d2.isLt⟩ = true := by
                  rw [← hd3_eq]; exact hCav d3 (by rw [hCe]; simp)
                have hle4 := card_le_4_of_triangle_f2_4 F d1 d2 ha1 ha2 ha3
                omega
      · -- Length 5: C = [d0, d1, d2, d3, d4] linearly independent in F_2^5 with sum = 16
        -- ⇒ {d0, d1, d2, d3} is a basis of F_2^4 and d4 = d0 ⊕ d1 ⊕ d2 ⊕ d3 ⇒ Clebsch!
        cases hCe : C with
        | nil => rw [hCe] at h5; cases h5
        | cons d0 r1 =>
          cases r1 with
          | nil => rw [hCe] at h5; simp at h5
          | cons d1 r2 =>
            cases r2 with
            | nil => rw [hCe] at h5; simp at h5
            | cons d2 r3 =>
              cases r3 with
              | nil => rw [hCe] at h5; simp at h5
              | cons d3 r4 =>
                cases r4 with
                | nil => rw [hCe] at h5; simp at h5
                | cons d4 r5 =>
                  cases r5 with
                  | cons _ _ => rw [hCe] at h5; simp at h5
                  | nil =>
                    have hCind' : ∀ k < 32, xorMaskLift 4 [d0, d1, d2, d3, d4] k = 0 → k = 0 := by
                      intro k hk hz
                      rw [← hCe] at hz; exact hCind k (by rw [h5]; exact hk) hz
                    have hall31 : xorMaskLift 4 [d0, d1, d2, d3, d4] 31 = 16 := by
                      have h31 : selectByMask [d0, d1, d2, d3, d4] 31 = [d0, d1, d2, d3, d4] := rfl
                      have hf := (selectByMask_props [d0, d1, d2, d3, d4] 31).2.2.1
                      rw [h31] at hf
                      have h16 : [d0, d1, d2, d3, d4].foldl (fun acc b => acc ^^^ (16 ||| b.val)) 0 = 16 := by
                        rw [← hCe, hCfold, hmeq]
                      exact hf.symm.trans h16
                    -- Show linMap4 d0 d1 d2 d3 is injective (trivial kernel)
                    have hker : ∀ x : Fin 16, (linMap4 d0 d1 d2 d3 x).val = 0 → x.val = 0 := by
                      intro x hx0
                      let v := xorMaskLift 4 [d0, d1, d2, d3, d4] x.val
                      have hv_mod : v % 16 = (linMap4 d0 d1 d2 d3 x).val := by
                        dsimp only [v, xorMaskLift, linMap4]
                        have h0 : (x.val % 2 == 1) = x.val.testBit 0 := by rw [Nat.testBit_zero]; rfl
                        have h1 : (x.val / 2 % 2 == 1) = x.val.testBit 1 := by
                          rw [Nat.testBit_succ, Nat.testBit_zero]; rfl
                        have h2 : (x.val / 2 / 2 % 2 == 1) = x.val.testBit 2 := by
                          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]; rfl
                        have h3 : (x.val / 2 / 2 / 2 % 2 == 1) = x.val.testBit 3 := by
                          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]; rfl
                        have h4 : (x.val / 2 / 2 / 2 / 2 % 2 == 1) = false := by
                          have : x.val / 2 / 2 / 2 / 2 = 0 := by omega
                          rw [this]; rfl
                        rw [h0, h1, h2, h3, h4]
                        simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
                        apply Nat.eq_of_testBit_eq; intro i
                        change (_ % 2 ^ 4).testBit i = _
                        rw [Nat.testBit_mod_two_pow]
                        by_cases hi : i < 4
                        · simp only [hi, decide_true, Bool.true_and, Nat.testBit_xor]
                          have hite : ∀ (b : Bool) (d : Fin 16),
                              (if b = true then 16 ||| d.val else 0).testBit i =
                              (if b = true then d.val else 0).testBit i := fun b d => by
                            cases b
                            · rfl
                            · simp only [↓reduceIte, testBit_lor_pow2_lt 4 d.val i hi]
                          rw [hite _ d0, hite _ d1, hite _ d2, hite _ d3]
                          simp only [Bool.xor_assoc]
                        · simp only [hi, decide_false, Bool.false_and]
                          have hlt : (if x.val.testBit 0 = true then d0.val else 0) ^^^
                              (if x.val.testBit 1 = true then d1.val else 0) ^^^
                              (if x.val.testBit 2 = true then d2.val else 0) ^^^
                              (if x.val.testBit 3 = true then d3.val else 0) < 16 := by
                            have a0 : (if x.val.testBit 0 = true then d0.val else 0) < 16 := by split; exact d0.isLt; decide
                            have a1 : (if x.val.testBit 1 = true then d1.val else 0) < 16 := by split; exact d1.isLt; decide
                            have a2 : (if x.val.testBit 2 = true then d2.val else 0) < 16 := by split; exact d2.isLt; decide
                            have a3 : (if x.val.testBit 3 = true then d3.val else 0) < 16 := by split; exact d3.isLt; decide
                            exact xor_lt16 (xor_lt16 (xor_lt16 a0 a1) a2) a3
                          exact (testBit_eq_false_of_lt_pow (n := 4) hlt (by omega)).symm
                      rw [hx0] at hv_mod
                      have hv_lt : v < 32 := xorMaskLift_lt 4 [d0, d1, d2, d3, d4] x.val
                      have hv_cases : v = 0 ∨ v = 16 := by omega
                      rcases hv_cases with hv0 | hv16
                      · exact hCind' x.val (by omega) hv0
                      · exfalso
                        have hv16' : xorMaskLift 4 [d0, d1, d2, d3, d4] x.val = 16 := hv16
                        have hcomp : xorMaskLift 4 [d0, d1, d2, d3, d4] (31 ^^^ x.val) = 0 := by
                          rw [xorMaskLift_xor, hall31, hv16', xor_self']
                        have hlt31 : 31 ^^^ x.val < 32 := Nat.xor_lt_two_pow (n := 5) (by decide) (by omega)
                        have hzero := hCind' (31 ^^^ x.val) hlt31 hcomp
                        have heq31 : x.val = 31 := (xor_eq_zero_iff'.mp hzero).symm
                        omega
                    have hinj := linMap4_inj_of_ker hker
                    have hperm := linMap4_perm_fin16 hinj
                    let F' : Fin 16 → Bool := fun x => F (linMap4 d0 d1 d2 d3 x)
                    have hF'card : subsetCard F' = subsetCard F := by
                      have hlen := (hperm.filter F).length_eq
                      rw [List.filter_map, List.length_map] at hlen; exact hlen
                    have hpull : ∀ (e : Fin 16), avoidsDir 4 F (linMap4 d0 d1 d2 d3 e) = true →
                        avoidsDir 4 F' e = true := by
                      intro e he
                      unfold avoidsDir; rw [List.all_eq_true]; intro v _
                      dsimp only [F']
                      have hlin : linMap4 d0 d1 d2 d3 ⟨v.val ^^^ e.val, xor_lt16 v.isLt e.isLt⟩ =
                          ⟨(linMap4 d0 d1 d2 d3 v).val ^^^ (linMap4 d0 d1 d2 d3 e).val,
                           xor_lt16 (linMap4 d0 d1 d2 d3 v).isLt (linMap4 d0 d1 d2 d3 e).isLt⟩ :=
                        Fin.ext (linMap4_xor d0 d1 d2 d3 v e)
                      rw [hlin]
                      exact List.all_eq_true.mp he (linMap4 d0 d1 d2 d3 v) (List.mem_finRange _)
                    have ha0 : avoidsDir 4 F d0 = true := hCav d0 (by rw [hCe]; simp)
                    have ha1 : avoidsDir 4 F d1 = true := hCav d1 (by rw [hCe]; simp)
                    have ha2 : avoidsDir 4 F d2 = true := hCav d2 (by rw [hCe]; simp)
                    have ha3 : avoidsDir 4 F d3 = true := hCav d3 (by rw [hCe]; simp)
                    have ha4 : avoidsDir 4 F d4 = true := hCav d4 (by rw [hCe]; simp)
                    rw [hCe] at hCxor0
                    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hCxor0
                    have hd4_eq : d4 = linMap4 d0 d1 d2 d3 ⟨15, by decide⟩ := by
                      apply Fin.ext
                      have h15 : (linMap4 d0 d1 d2 d3 ⟨15, by decide⟩).val =
                          d0.val ^^^ d1.val ^^^ d2.val ^^^ d3.val := rfl
                      rw [h15]
                      exact (xor_eq_zero_iff'.mp hCxor0).symm
                    have hm1 : linMap4 d0 d1 d2 d3 ⟨1, by decide⟩ = d0 :=
                      Fin.ext (by change d0.val ^^^ 0 ^^^ 0 ^^^ 0 = d0.val; simp)
                    have hm2 : linMap4 d0 d1 d2 d3 ⟨2, by decide⟩ = d1 :=
                      Fin.ext (by change 0 ^^^ d1.val ^^^ 0 ^^^ 0 = d1.val; simp)
                    have hm4 : linMap4 d0 d1 d2 d3 ⟨4, by decide⟩ = d2 :=
                      Fin.ext (by change 0 ^^^ 0 ^^^ d2.val ^^^ 0 = d2.val; simp)
                    have hm8 : linMap4 d0 d1 d2 d3 ⟨8, by decide⟩ = d3 :=
                      Fin.ext (by change 0 ^^^ 0 ^^^ 0 ^^^ d3.val = d3.val; simp)
                    have hle5 := clebsch_indep_le_5 F'
                      (hpull ⟨1, by decide⟩ (by rw [hm1]; exact ha0))
                      (hpull ⟨2, by decide⟩ (by rw [hm2]; exact ha1))
                      (hpull ⟨4, by decide⟩ (by rw [hm4]; exact ha2))
                      (hpull ⟨8, by decide⟩ (by rw [hm8]; exact ha3))
                      (hpull ⟨15, by decide⟩ (by rw [← hd4_eq]; exact ha4))
                    omega

/-! ## Section 4. Tensor-Orthogonality Hadamard-Product Rank Bound & All-`n ≥ 7` Sub-Half-Density -/

/-- Bitwise Kronecker product `a ⊗ b` packed into `k * k` bits. -/
def kron (k a b : Nat) : Nat :=
  bitMask (fun idx => a.testBit (idx / k) && b.testBit (idx % k)) (k * k)

private theorem parityDot_add (r s a b : Nat) :
    parityDot (r + s) a b =
      xor (parityDot r a b)
          (parityDot s (a >>> r) (b >>> r)) := by
  induction s with
  | zero => simp [parityDot]
  | succ t ih =>
    have heq : r + (t + 1) = (r + t) + 1 := by omega
    rw [heq, parityDot, ih, parityDot]
    simp only [Nat.testBit_shiftRight]
    cases parityDot r a b <;> cases parityDot t (a >>> r) (b >>> r) <;>
      cases (a.testBit (r + t) && b.testBit (r + t)) <;> rfl

/-- Exact Kronecker dot-product identity: `⟨a ⊗ b, c ⊗ d⟩_{k^2} = ⟨a, c⟩_k ∧ ⟨b, d⟩_k`. -/
theorem parityDot_kron (k a b c d : Nat) :
    parityDot (k * k) (kron k a b) (kron k c d) = (parityDot k a c && parityDot k b d) := by
  cases k with
  | zero => rfl
  | succ k0 =>
    let K := k0 + 1
    have hKpos : 0 < K := Nat.succ_pos k0
    have hrow : ∀ r s, r < K → s ≤ K →
        parityDot (r * K + s) (kron K a b) (kron K c d) =
        xor (parityDot (r * K) (kron K a b) (kron K c d))
            ((a.testBit r && c.testBit r) && parityDot s b d) := by
      intro r s hr
      induction s with
      | zero => intro _; simp [parityDot]
      | succ t ih =>
        intro ht
        have heq : r * K + (t + 1) = (r * K + t) + 1 := by omega
        have hltKK : r * K + t < K * K := by
          have h1 : (r + 1) * K ≤ K * K := Nat.mul_le_mul_right K hr
          rw [Nat.succ_mul] at h1; omega
        have hdiv : (r * K + t) / K = r := by
          rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt (by omega : t < K), Nat.add_zero]
        have hmod : (r * K + t) % K = t := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t < K)]
        rw [heq, parityDot, ih (by omega), parityDot]
        simp only [kron, bitMask_testBit, hltKK, ↓reduceIte, hdiv, hmod]
        cases parityDot (r * K) (bitMask (fun idx => a.testBit (idx / K) && b.testBit (idx % K)) (K * K))
                                (bitMask (fun idx => c.testBit (idx / K) && d.testBit (idx % K)) (K * K)) <;>
          cases a.testBit r <;> cases c.testBit r <;>
          cases b.testBit t <;> cases d.testBit t <;> cases parityDot t b d <;> rfl
    have houter : ∀ r, r ≤ K →
        parityDot (r * K) (kron K a b) (kron K c d) = (parityDot r a c && parityDot K b d) := by
      intro r; induction r with
      | zero => intro _; simp [parityDot]
      | succ r0 ihr =>
        intro hr
        have heq : (r0 + 1) * K = r0 * K + K := by rw [Nat.succ_mul]
        rw [heq, hrow r0 K (by omega) (Nat.le_refl K), ihr (by omega)]
        change xor (parityDot r0 a c && parityDot K b d) ((a.testBit r0 && c.testBit r0) && parityDot K b d) =
               (xor (parityDot r0 a c) (a.testBit r0 && c.testBit r0) && parityDot K b d)
        cases parityDot r0 a c <;> cases (a.testBit r0 && c.testBit r0) <;> cases parityDot K b d <;> rfl
    exact houter K (Nat.le_refl K)

/-- Subset XOR over `m` vectors indexed by a bitmask `mask < 2^m`. -/
def xorSubset : (m : Nat) → (Fin m → Nat) → Nat → Nat
  | 0, _, _ => 0
  | r + 1, w, mask =>
    xorSubset r (fun i => w ⟨i.val, by omega⟩) mask ^^^
      (if mask.testBit r then w ⟨r, Nat.lt_succ_self r⟩ else 0)

private theorem xorSubset_lt (D : Nat) : ∀ (m : Nat) (w : Fin m → Nat),
    (∀ i, w i < 2 ^ D) → ∀ mask, xorSubset m w mask < 2 ^ D
  | 0, _, _, _ => pow2_pos' D
  | r + 1, w, hw, mask => by
    simp only [xorSubset]
    have h1 := xorSubset_lt D r (fun i => w ⟨i.val, by omega⟩) (fun i => hw _) mask
    have h2 : (if mask.testBit r = true then w ⟨r, Nat.lt_succ_self r⟩ else 0) < 2 ^ D := by
      split
      · exact hw _
      · exact pow2_pos' D
    exact Nat.xor_lt_two_pow h1 h2

private theorem parityDot_xorSubset_orth (D : Nat) :
    ∀ (m : Nat) (w : Fin m → Nat) (z : Nat) (j : Nat) (_hj : j < m),
      (∀ i : Fin m, parityDot D (w i) z = decide (i.val = j)) →
      ∀ mask, parityDot D (xorSubset m w mask) z = mask.testBit j
  | 0, _, _, _, hj, _, _ => by omega
  | r + 1, w, z, j, hj, horth, mask => by
    simp only [xorSubset, parityDot_xor_left]
    by_cases hjr : j = r
    · subst hjr
      have hprev : ∀ (t : Nat) (wt : Fin t → Nat),
          (∀ i : Fin t, parityDot D (wt i) z = false) →
          parityDot D (xorSubset t wt mask) z = false := by
        intro t; induction t with
        | zero => intro _ _; exact parityDot_zero_left D z
        | succ s ihs =>
          intro ws hws
          simp only [xorSubset, parityDot_xor_left, ihs (fun i => ws ⟨i.val, by omega⟩) (fun i => hws _)]
          cases mask.testBit s
          · simp [parityDot_zero_left]
          · simp [hws ⟨s, Nat.lt_succ_self s⟩]
      rw [hprev j (fun i => w ⟨i.val, by omega⟩) (fun i => by
        have h := horth ⟨i.val, by omega⟩
        simp only [show i.val ≠ j by omega, decide_false] at h; exact h)]
      have hself := horth ⟨j, Nat.lt_succ_self j⟩
      simp only [decide_true] at hself
      cases mask.testBit j <;> simp [parityDot_zero_left, hself]
    · have hlt : j < r := by omega
      have hrec := parityDot_xorSubset_orth D r (fun i => w ⟨i.val, by omega⟩) z j hlt
        (fun i => horth ⟨i.val, by omega⟩) mask
      have htop := horth ⟨r, Nat.lt_succ_self r⟩
      simp only [show r ≠ j by omega, decide_false] at htop
      rw [hrec]
      cases mask.testBit r <;> simp [parityDot_zero_left, htop]

/-- **15-Line Tensor-Orthogonality Rank Bound (`tensor_orthogonality_rank_bound`)**:
    If `u_i, v_i ∈ F_2^k` (`i < m`) satisfy `⟨u_i, v_j⟩ · ⟨v_i, u_j⟩ = δ_{i, j}`, then `m ≤ k^2`.
    Zero linear-algebra / matrix libraries required! -/
theorem tensor_orthogonality_rank_bound {k m : Nat} (u v : Fin m → Nat)
    (hdiag : ∀ i : Fin m, (parityDot k (u i) (v i) && parityDot k (v i) (u i)) = true)
    (hoff : ∀ i j : Fin m, i ≠ j → (parityDot k (u i) (v j) && parityDot k (v i) (u j)) = false) :
    m ≤ k * k := by
  let w : Fin m → Nat := fun i => kron k (u i) (v i)
  let z : Fin m → Nat := fun j => kron k (v j) (u j)
  have hw_lt : ∀ i, w i < 2 ^ (k * k) := fun i => bitMask_lt _ (k * k)
  have horth : ∀ i j : Fin m, parityDot (k * k) (w i) (z j) = decide (i.val = j.val) := by
    intro i j
    dsimp only [w, z]
    rw [parityDot_kron]
    by_cases h : i = j
    · subst h; simp [hdiag i]
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [hoff i j h, hne]
  have hpow_le : 2 ^ m ≤ 2 ^ (k * k) := by
    apply Classical.byContradiction; intro hgt
    have hlt : 2 ^ (k * k) < 2 ^ m := by omega
    let f : Fin (2 ^ m) → Fin (2 ^ (k * k)) :=
      fun mask => ⟨xorSubset m w mask.val, xorSubset_lt (k * k) m w hw_lt mask.val⟩
    obtain ⟨m1, m2, hne, hfeq⟩ := finite_pigeonhole hlt f
    apply hne; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < m
    · have h1 := parityDot_xorSubset_orth (k * k) m w (z ⟨j, hj⟩) j hj (fun i => horth i ⟨j, hj⟩) m1.val
      have h2 := parityDot_xorSubset_orth (k * k) m w (z ⟨j, hj⟩) j hj (fun i => horth i ⟨j, hj⟩) m2.val
      have hv : xorSubset m w m1.val = xorSubset m w m2.val := congrArg Fin.val hfeq
      rw [← h1, ← h2, hv]
    · rw [testBit_eq_false_of_lt_pow m1.isLt (by omega),
          testBit_eq_false_of_lt_pow m2.isLt (by omega)]
  apply Classical.byContradiction; intro hgt
  have hlt : 2 ^ (k * k) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- General Hadamard-Product Rank Bound: any `m` distinct fibers `(c_i, φ_i)` in `F_2^n` with
    pairwise `⟨φ_i, c_i ⊕ c_j⟩ ∨ ⟨φ_j, c_i ⊕ c_j⟩` satisfy `m ≤ (n + 1)^2`. -/
theorem hadamard_bound_general {n m : Nat} (c φ : Fin m → Fin (2 ^ n))
    (hcross : ∀ i j : Fin m, i ≠ j →
      parityDot n (φ i).val ((c i).val ^^^ (c j).val) = true ∨
      parityDot n (φ j).val ((c i).val ^^^ (c j).val) = true) :
    m ≤ (n + 1) * (n + 1) := by
  let u : Fin m → Nat := fun i =>
    (if !(parityDot n (φ i).val (c i).val) then 2 ^ n else 0) ||| (φ i).val
  let v : Fin m → Nat := fun j => 2 ^ n ||| (c j).val
  have hdot : ∀ i j : Fin m, parityDot (n + 1) (u i) (v j) = !(parityDot n (φ i).val ((c i).val ^^^ (c j).val)) := by
    intro i j
    dsimp only [u, v]
    rw [parityDot_comm, parityDot_succ_lor_pow2 n (c j).val _ (c j).isLt]
    have hbit : ((if !(parityDot n (φ i).val (c i).val) then 2 ^ n else 0) ||| (φ i).val).testBit n =
        !(parityDot n (φ i).val (c i).val) := by
      rw [Nat.testBit_or, testBit_eq_false_of_lt_pow (φ i).isLt (Nat.le_refl n), Bool.or_false]
      cases parityDot n (φ i).val (c i).val
      · simp
      · simp
    have hmod : ((if !(parityDot n (φ i).val (c i).val) then 2 ^ n else 0) ||| (φ i).val) % 2 ^ n = (φ i).val := by
      cases parityDot n (φ i).val (c i).val
      · exact lor_pow2_mod n (φ i).val (φ i).isLt
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_or]
        exact Nat.mod_eq_of_lt (φ i).isLt
    rw [hbit, hmod, parityDot_comm n (c j).val (φ i).val, parityDot_xor_right]
    cases parityDot n (φ i).val (c i).val <;> cases parityDot n (φ i).val (c j).val <;> rfl
  apply tensor_orthogonality_rank_bound (k := n + 1) u v
  · intro i
    rw [hdot i i, parityDot_comm (n + 1) (v i) (u i), hdot i i, xor_self', parityDot_zero_right]; rfl
  · intro i j hne
    rw [hdot i j, parityDot_comm (n + 1) (v i) (u j), hdot j i]
    have hcomm : (c j).val ^^^ (c i).val = (c i).val ^^^ (c j).val := Nat.xor_comm _ _
    rw [hcomm]
    rcases hcross i j hne with h1 | h2
    · simp [h1]
    · simp [h2]

/-- Heavy-Fiber Hadamard-Product Rank Bound: if additionally `⟨φ_i, c_i⟩ = 1` for every `i`,
    the `+1` homogenization coordinate vanishes, sharpening the bound to `m ≤ n^2`! -/
theorem hadamard_bound_heavy {n m : Nat} (c φ : Fin m → Fin (2 ^ n))
    (hdiag : ∀ i : Fin m, parityDot n (φ i).val (c i).val = true)
    (hcross : ∀ i j : Fin m, i ≠ j →
      parityDot n (φ i).val ((c i).val ^^^ (c j).val) = true ∨
      parityDot n (φ j).val ((c i).val ^^^ (c j).val) = true) :
    m ≤ n * n := by
  apply tensor_orthogonality_rank_bound (k := n) (fun i => (φ i).val) (fun i => (c i).val)
  · intro i; rw [parityDot_comm n (c i).val (φ i).val, hdiag i]; rfl
  · intro i j hne
    rw [parityDot_comm n (c i).val (φ j).val]
    have h1 := hcross i j hne
    rw [parityDot_xor_right, hdiag i,
        Nat.xor_comm (c i).val (c j).val, parityDot_xor_right, hdiag j] at h1
    cases ha : parityDot n (φ i).val (c j).val <;> cases hb : parityDot n (φ j).val (c i).val <;>
      simp [ha, hb] at h1 ⊢

/-- Exponential inequality: `n^2 + 1 < 2^(n-1)` for all `n ≥ 7`, with `2^(n-1) - n^2 - 1 ≥ 14`. -/
private theorem sq_add_one_lt_pow_pred {n : Nat} (hn : 7 ≤ n) :
    n * n + 14 ≤ 2 ^ (n - 1) := by
  have haux : ∀ k : Nat, (k + 7) * (k + 7) + 14 ≤ 2 ^ (k + 6) := by
    intro k; induction k with
    | zero => decide
    | succ r ih =>
      have hpow : 2 ^ (r + 1 + 6) = 2 * 2 ^ (r + 6) := by
        rw [show r + 1 + 6 = (r + 6) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hsq : (r + 1 + 7) * (r + 1 + 7) = (r + 7) * (r + 7) + 2 * (r + 7) + 1 := by
        have hstep : r + 1 + 7 = (r + 7) + 1 := by omega
        rw [hstep, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have hlin : 2 * (r + 7) + 1 ≤ (r + 7) * (r + 7) + 14 := by
        have h7 : 7 * (r + 7) ≤ (r + 7) * (r + 7) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
  have h := haux (n - 7)
  have h1 : n - 7 + 7 = n := by omega
  have h2 : n - 7 + 6 = n - 1 := by omega
  rw [h1, h2] at h; exact h

theorem nodup_getElem_inj' {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: as, hnd, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    have hmem : a ∈ as := by
      have hEq : a = as[j]'(Nat.lt_of_succ_lt_succ hj) := heq
      rw [hEq]; exact List.getElem_mem _
    exact absurd hmem hnd.1
  | a :: as, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    have hmem : a ∈ as := by
      have hEq : a = as[i]'(Nat.lt_of_succ_lt_succ hi) := heq.symm
      rw [hEq]; exact List.getElem_mem _
    exact absurd hmem hnd.1
  | a :: as, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    have := nodup_getElem_inj' hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    omega

/-- **All-`n ≥ 7` Exponential Sub-Half-Density Theorem (`z4Pow_exponential_subhalf_ge_7`)**:
    For EVERY `n ≥ 7` and EVERY 4-AP-free subset `S ⊆ (Z/4Z)^n`:
      `|S| + (2^(n-1) - n^2 - 1) ≤ 2^(2n-1) = 4^n / 2`,
    giving a strict exponential deficit `≥ 2^(n-1) - n^2 - 1 ≥ 14` below half-density! -/
theorem z4Pow_exponential_subhalf_ge_7 {n : Nat} (hn : 7 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    subsetCard S + (2 ^ (n - 1) - n * n - 1) ≤ 2 ^ (2 * n - 1) ∧
    subsetCard S < 2 ^ (2 * n - 1) := by
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow_2n : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hgap : n * n + 14 ≤ 2 ^ (n - 1) := sq_add_one_lt_pow_pred hn
  have hgap_gen : (n + 1) * (n + 1) ≤ 2 ^ n := by
    have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have hlin : 2 * n + 1 ≤ n * n := by
      have h7 : 7 * n ≤ n * n := Nat.mul_le_mul_right n hn
      omega
    omega
  have hbound : subsetCard S + (2 ^ (n - 1) - n * n - 1) ≤ 2 ^ (2 * n - 1) := by
    by_cases hheavy : ∃ c0 : Fin (2 ^ n), 2 ^ (n - 1) < subsetCard (sliceAt n S c0)
    · -- Case 2: Heavy fiber c0 -> translate c0 to 0
      obtain ⟨c0, hc0⟩ := hheavy
      let e0 := z4Pack' n c0.val 0 c0.isLt (pow2_pos' n)
      let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
      have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
      rw [← hTcard]
      have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) := by
        have hsame : sliceAt n T ⟨0, pow2_pos' n⟩ = sliceAt n S c0 := by
          funext v; simp only [sliceAt_eq', T, e0]
          rw [z4Pow_mul_pack']; congr 1
          apply z4Pack'_ext
          · exact Nat.xor_zero _
          · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
        rw [hsame]; exact hc0
      have hTc_av : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
        intro c hc0'
        have hne0 : (⟨0, pow2_pos' n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
        have hcr := ap4Free_avoids_cross hTfree hne0
        have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos' n) c.isLt⟩ : Fin (2 ^ n)) = c :=
          Fin.ext (Nat.zero_xor c.val)
        rw [hd_eq] at hcr
        rcases hcr with h0 | hc
        · exfalso; have hb := card_le_half_of_avoids (sliceAt n T ⟨0, pow2_pos' n⟩) c h0; omega
        · exact hc
      have hTc_le : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
        intro c hc0'; have hb := card_le_half_of_avoids (sliceAt n T c) c (hTc_av c hc0'); omega
      -- Collect half-cube nonzero fibers H
      let isHalf : Fin (2 ^ n) → Bool := fun c => decide (c.val ≠ 0 ∧ subsetCard (sliceAt n T c) = 2 ^ (n - 1))
      let Hlist := (List.finRange (2 ^ n)).filter isHalf
      have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
      -- Extract φ_i via halfCube_hyperplane_dominated for each element of Hlist
      have hH_le_sq : Hlist.length ≤ n * n := by
        let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
        have hc_prop : ∀ i : Fin Hlist.length,
            (cFn i).val ≠ 0 ∧ 2 * subsetCard (sliceAt n T (cFn i)) = 2 ^ n := by
          intro i
          have hmem : Hlist[i] ∈ Hlist := List.getElem_mem i.isLt
          have hp := of_decide_eq_true (List.mem_filter.mp hmem).2
          exact ⟨hp.1, by rw [hp.2]; omega⟩
        have hExPhi : ∀ i : Fin Hlist.length,
            ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
              avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n φ.val d.val = true :=
          fun i => halfCube_hyperplane_dominated (sliceAt n T (cFn i)) (hc_prop i).2
        let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
        have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n T (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
          fun i => Classical.choose_spec (hExPhi i)
        apply hadamard_bound_heavy cFn φFn
        · intro i; exact hφSpec i (cFn i) (hTc_av (cFn i) (hc_prop i).1)
        · intro i j hne
          have hc_ne : cFn i ≠ cFn j := by
            intro heq
            have hidx := nodup_getElem_inj' hH_nd i.isLt j.isLt heq
            exact hne (Fin.ext hidx)
          rcases ap4Free_avoids_cross hTfree hc_ne with h1 | h2
          · exact Or.inl (hφSpec i _ h1)
          · exact Or.inr (hφSpec j _ h2)
      -- Sum fiber sizes split by `c = 0`, `isHalf c`, and remaining nonzero fibers `≤ 2^(n-1) - 1`
      rw [subsetCard_eq_sumN_slices]
      let nz := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
      have hsplit0 := sumN_filter_split (fun c => subsetCard (sliceAt n T c)) (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
      have hzero_list : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).Perm [⟨0, pow2_pos' n⟩] :=
        (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _))
          (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
          by_cases h : x.val = 0
          · have hx0 : x = ⟨0, pow2_pos' n⟩ := Fin.ext h
            simp [hx0]
          · have hne : x ≠ ⟨0, pow2_pos' n⟩ := fun heq => h (congrArg Fin.val heq)
            simp [h, hne]
      have hzero_sum : sumN (fun c => subsetCard (sliceAt n T c))
          ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 2 ^ n := by
        rw [sumN_perm _ hzero_list]; simp only [sumN, Nat.add_zero]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hnz_len : nz.length = 2 ^ n - 1 := by
        have hsp := sumN_filter_split (fun _ => 1) (fun c => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
        rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
        have hlen1 : ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).length = 1 := by
          simpa using hzero_list.length_eq
        have h1 : 2 ^ n = nz.length + ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))).length := hsp
        omega
      have hsplitH := sumN_filter_split (fun c => subsetCard (sliceAt n T c)) isHalf nz
      have hH_perm : (nz.filter isHalf).Perm Hlist := by
        rw [List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange _))) hH_nd]
        intro x; simp only [Hlist, isHalf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨_, h2⟩; exact h2
        · intro h2; exact ⟨h2.1, h2⟩
      have hH_sum : sumN (fun c => subsetCard (sliceAt n T c)) (nz.filter isHalf) ≤ Hlist.length * 2 ^ (n - 1) := by
        rw [sumN_perm _ hH_perm]
        have hle := sumN_le (fun c => subsetCard (sliceAt n T c)) (fun _ => 2 ^ (n - 1)) Hlist
          (fun c hc => by
            have hp := of_decide_eq_true (List.mem_filter.mp hc).2
            omega)
        rw [sumN_const] at hle; exact hle
      have hrem_len : (nz.filter (fun c => !(isHalf c))).length = 2 ^ n - 1 - Hlist.length := by
        have hsp := sumN_filter_split (fun _ => 1) isHalf nz
        rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
        omega
      have hrem_sum : sumN (fun c => subsetCard (sliceAt n T c)) (nz.filter (fun c => !(isHalf c))) ≤
          (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 1) := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n T c)) (fun _ => 2 ^ (n - 1) - 1)
          (nz.filter (fun c => !(isHalf c))) (fun c hc => by
            have h1 := List.mem_filter.mp hc
            have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
            have hle' := hTc_le c hc0'
            have hne' : subsetCard (sliceAt n T c) ≠ 2 ^ (n - 1) := by
              intro heq
              have ht : isHalf c = true := decide_eq_true ⟨hc0', heq⟩
              have hf := h1.2; rw [ht] at hf; cases hf
            omega)
        rw [sumN_const, hrem_len] at hle; exact hle
      -- Combine: |T| ≤ 2^n + |H|*2^(n-1) + (2^n - 1 - |H|)*(2^(n-1) - 1) = 2^(2n-1) - (2^(n-1) - |H| - 1)
      have hposH : 1 ≤ 2 ^ (n - 1) := pow2_pos' (n - 1)
      have hH_lt : Hlist.length ≤ 2 ^ n - 1 := by omega
      have halg : 2 ^ n + Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 1) +
          (2 ^ (n - 1) - n * n - 1) ≤ 2 ^ (2 * n - 1) := by
        have hsub : (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 1) + (2 ^ n - 1 - Hlist.length) =
            (2 ^ n - 1 - Hlist.length) * 2 ^ (n - 1) := by
          have : 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) := by omega
          calc (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 1) + (2 ^ n - 1 - Hlist.length)
              = (2 ^ n - 1 - Hlist.length) * ((2 ^ (n - 1) - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = (2 ^ n - 1 - Hlist.length) * 2 ^ (n - 1) := by rw [this]
        have hsum_m : Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * 2 ^ (n - 1) =
            (2 ^ n - 1) * 2 ^ (n - 1) := by
          rw [← Nat.add_mul, show Hlist.length + (2 ^ n - 1 - Hlist.length) = 2 ^ n - 1 by omega]
        have htop : (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by
          rw [hpow_2n]
          calc (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1)
              = (2 ^ n - 1 + 1) * 2 ^ (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = 2 ^ n * 2 ^ (n - 1) := by rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega]
        omega
      have htot_le : sumN (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) ≤
          2 ^ n + Hlist.length * 2 ^ (n - 1) + (2 ^ n - 1 - Hlist.length) * (2 ^ (n - 1) - 1) := by
        have hs1 : sumN (fun c => subsetCard (sliceAt n T c)) (List.finRange (2 ^ n)) =
            sumN (fun c => subsetCard (sliceAt n T c)) nz +
            sumN (fun c => subsetCard (sliceAt n T c)) ((List.finRange (2 ^ n)).filter (fun c => !(decide (c.val ≠ 0)))) := hsplit0
        omega
      exact Nat.le_trans (Nat.add_le_add_right htot_le _) halg
    · -- Case 1: No heavy fiber (`∀ c, |F_c| ≤ 2^(n-1)`)
      have hall_le : ∀ c : Fin (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
        intro c
        apply Classical.byContradiction; intro hgt
        exact hheavy ⟨c, by omega⟩
      let isHalf : Fin (2 ^ n) → Bool := fun c => decide (subsetCard (sliceAt n S c) = 2 ^ (n - 1))
      let Hlist := (List.finRange (2 ^ n)).filter isHalf
      have hH_nd : Hlist.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
      have hH_le_sq : Hlist.length ≤ (n + 1) * (n + 1) := by
        let cFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Hlist[i]
        have hc_half : ∀ i : Fin Hlist.length, 2 * subsetCard (sliceAt n S (cFn i)) = 2 ^ n := by
          intro i
          have hp : subsetCard (sliceAt n S (cFn i)) = 2 ^ (n - 1) :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
          rw [hp]; omega
        have hExPhi : ∀ i : Fin Hlist.length,
            ∃ φ : Fin (2 ^ n), ∀ d : Fin (2 ^ n),
              avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n φ.val d.val = true :=
          fun i => halfCube_hyperplane_dominated (sliceAt n S (cFn i)) (hc_half i)
        let φFn : Fin Hlist.length → Fin (2 ^ n) := fun i => Classical.choose (hExPhi i)
        have hφSpec : ∀ i : Fin Hlist.length, ∀ d : Fin (2 ^ n),
            avoidsDir n (sliceAt n S (cFn i)) d = true → parityDot n (φFn i).val d.val = true :=
          fun i => Classical.choose_spec (hExPhi i)
        apply hadamard_bound_general cFn φFn
        intro i j hne
        have hc_ne : cFn i ≠ cFn j := fun heq => hne (Fin.ext (nodup_getElem_inj' hH_nd i.isLt j.isLt heq))
        rcases ap4Free_avoids_cross hfree hc_ne with h1 | h2
        · exact Or.inl (hφSpec i _ h1)
        · exact Or.inr (hφSpec j _ h2)
      rw [subsetCard_eq_sumN_slices, sumN_filter_split _ isHalf (List.finRange (2 ^ n))]
      have hH_sum : sumN (fun c => subsetCard (sliceAt n S c)) Hlist ≤ Hlist.length * 2 ^ (n - 1) := by
        have hle := sumN_le _ (fun _ => 2 ^ (n - 1)) Hlist (fun c _ => hall_le c)
        rw [sumN_const] at hle; exact hle
      have hrem_len : ((List.finRange (2 ^ n)).filter (fun c => !(isHalf c))).length = 2 ^ n - Hlist.length := by
        have hsp := sumN_filter_split (fun _ => 1) isHalf (List.finRange (2 ^ n))
        rw [sumN_const, sumN_const, sumN_const, List.length_finRange, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
        have h1 : 2 ^ n = Hlist.length + ((List.finRange (2 ^ n)).filter (fun c => !(isHalf c))).length := hsp
        omega
      have hrem_sum : sumN (fun c => subsetCard (sliceAt n S c))
          ((List.finRange (2 ^ n)).filter (fun c => !(isHalf c))) ≤
          (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 1) := by
        have hle := sumN_le (fun c => subsetCard (sliceAt n S c)) (fun _ => 2 ^ (n - 1) - 1)
          ((List.finRange (2 ^ n)).filter (fun c => !(isHalf c))) (fun c hc => by
          have h1 := List.mem_filter.mp hc
          have hle' := hall_le c
          have hne' : subsetCard (sliceAt n S c) ≠ 2 ^ (n - 1) := by
            intro heq; have ht : isHalf c = true := decide_eq_true heq
            have hf := h1.2; rw [ht] at hf; cases hf
          omega)
        rw [sumN_const, hrem_len] at hle; exact hle
      have hsub : (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 1) + (2 ^ n - Hlist.length) =
          (2 ^ n - Hlist.length) * 2 ^ (n - 1) := by
        have : 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) := by have := pow2_pos' (n - 1); omega
        calc (2 ^ n - Hlist.length) * (2 ^ (n - 1) - 1) + (2 ^ n - Hlist.length)
            = (2 ^ n - Hlist.length) * ((2 ^ (n - 1) - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 ^ n - Hlist.length) * 2 ^ (n - 1) := by rw [this]
      have hsum_m : Hlist.length * 2 ^ (n - 1) + (2 ^ n - Hlist.length) * 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by
        rw [← Nat.add_mul, hpow_2n, show Hlist.length + (2 ^ n - Hlist.length) = 2 ^ n by omega]
      have hdef_cmp : 2 ^ (n - 1) - n * n - 1 ≤ 2 ^ n - (n + 1) * (n + 1) := by
        have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
        have h2n : 2 * n ≤ 2 ^ (n - 1) := by
          have h7 : 7 * n ≤ n * n := Nat.mul_le_mul_right n hn
          omega
        omega
      change sumN (fun c => subsetCard (sliceAt n S c)) Hlist +
        sumN (fun c => subsetCard (sliceAt n S c)) ((List.finRange (2 ^ n)).filter (fun c => !(isHalf c))) +
        (2 ^ (n - 1) - n * n - 1) ≤ 2 ^ (2 * n - 1)
      omega
  exact ⟨hbound, by omega⟩

/-! ## Section 5. Exact Closure `α_4(Z_4^4) = 128` (`Q13`) & Balanced Extremal Rigidity -/

/-- Valid hyperplanes `φ ∈ Fin 16` with `⟨φ, c⟩ = 1` (length 8 for every nonzero `c`). -/
def validPhis4 (c : Nat) : List Nat :=
  (List.range 16).filter (fun φ => parityDot 4 φ c)

def nodesOrbitA : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def nodesOrbitB : List Nat := [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- Exact 96-variable, 1,068-clause CNF matching our pure-RUP CaDiCaL LRAT certificates. -/
def orbitCNF (nodes : List Nat) : List Clause :=
  let alo : List Clause :=
    (List.range 12).map fun i => (List.range 8).map fun k => posLit (8 * i + k)
  let conflicts : List Clause :=
    (List.range 12).flatMap fun i =>
      let ci := nodes.getD i 0
      let pi := validPhis4 ci
      (List.range 12).flatMap fun j =>
        if i < j then
          let cj := nodes.getD j 0
          let pj := validPhis4 cj
          (List.range 8).flatMap fun k1 =>
            if parityDot 4 (pi.getD k1 0) cj then
              (List.range 8).flatMap fun k2 =>
                if parityDot 4 (pj.getD k2 0) ci then
                  [[negLit (8 * i + k1), negLit (8 * j + k2)]]
                else []
            else []
        else []
  alo ++ conflicts

/-- Pure-kernel LRAT verification of Orbit A (`missing = {1, 2, 3}`, 322 RUP steps). -/
theorem check_lrat_orbitA : checkLRAT 96 (orbitCNF nodesOrbitA) lratStepsOrbitA = true := by decide

/-- Pure-kernel LRAT verification of Orbit B (`missing = {1, 2, 4}`, 454 RUP steps). -/
theorem check_lrat_orbitB : checkLRAT 96 (orbitCNF nodesOrbitB) lratStepsOrbitB = true := by decide

/-- Soundness bridge: any function `φ : Fin 16 → Fin 16` satisfying the heavy-fiber
    skew-hyperplane constraints on all 12 nodes of `nodes` satisfies `orbitCNF nodes`. -/
private theorem orbitCNF_unsat_of_lrat (nodes : List Nat) (steps : List LRATStep)
    (hnz : ∀ i, i < 12 → 1 ≤ nodes.getD i 0 ∧ nodes.getD i 0 < 16)
    (hcheck : checkLRAT 96 (orbitCNF nodes) steps = true)
    (φ : Fin 16 → Fin 16)
    (hdiag : ∀ i (hi : i < 12), parityDot 4 (φ ⟨nodes.getD i 0, (hnz i hi).2⟩).val (nodes.getD i 0) = true)
    (hconf : ∀ i (hi : i < 12) j (hj : j < 12), i < j →
      ¬ (parityDot 4 (φ ⟨nodes.getD i 0, (hnz i hi).2⟩).val (nodes.getD j 0) = true ∧
         parityDot 4 (φ ⟨nodes.getD j 0, (hnz j hj).2⟩).val (nodes.getD i 0) = true)) :
    False := by
  have hvp_len : ∀ c, 1 ≤ c → c < 16 → (validPhis4 c).length = 8 := by
    have hchk : ((List.range 16).filter (fun c => decide (1 ≤ c))).all
        (fun c => decide ((validPhis4 c).length = 8)) = true := by decide
    intro c hc1 hc16
    have hm : c ∈ (List.range 16).filter (fun c => decide (1 ≤ c)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc16, decide_eq_true hc1⟩
    exact of_decide_eq_true (List.all_eq_true.mp hchk c hm)
  let α : Nat → Bool := fun v =>
    let i := v / 8
    let k := v % 8
    if hi : i < 12 then
      decide ((validPhis4 (nodes.getD i 0)).getD k 0 = (φ ⟨nodes.getD i 0, (hnz i hi).2⟩).val)
    else false
  have hα_ik : ∀ i (hi : i < 12), ∀ k < 8,
      α (8 * i + k) = decide ((validPhis4 (nodes.getD i 0)).getD k 0 = (φ ⟨nodes.getD i 0, (hnz i hi).2⟩).val) := by
    intro i hi k hk
    dsimp only [α]
    have hdiv : (8 * i + k) / 8 = i := by omega
    have hmod : (8 * i + k) % 8 = k := by omega
    simp only [hdiv, hmod, hi, ↓reduceDIte]
  have hsat : evalCNF α (orbitCNF nodes) = true := by
    unfold orbitCNF
    rw [evalCNF_append, Bool.and_eq_true]
    constructor
    · rw [evalCNF_iff]; intro cl hcl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
      have hilt : i < 12 := List.mem_range.mp hi
      have hci := hnz i hilt
      have hmem : (φ ⟨nodes.getD i 0, hci.2⟩).val ∈ validPhis4 (nodes.getD i 0) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (φ _).isLt, hdiag i hilt⟩
      obtain ⟨k, hklt, hkeq⟩ := List.getElem_of_mem hmem
      have hk8 : k < 8 := by rw [hvp_len _ hci.1 hci.2] at hklt; exact hklt
      rw [evalClause_iff]
      refine ⟨posLit (8 * i + k), List.mem_map.mpr ⟨k, List.mem_range.mpr hk8, rfl⟩, ?_⟩
      rw [evalLit_posLit, hα_ik i hilt k hk8, decide_eq_true_eq]
      have hget : (validPhis4 (nodes.getD i 0)).getD k 0 = (validPhis4 (nodes.getD i 0))[k]'hklt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
      rw [hget, hkeq]
    · rw [evalCNF_iff]; intro cl hcl
      obtain ⟨i, hi, h1⟩ := List.mem_flatMap.mp hcl
      have hilt : i < 12 := List.mem_range.mp hi
      obtain ⟨j, hj, h2⟩ := List.mem_flatMap.mp h1
      have hjlt : j < 12 := List.mem_range.mp hj
      split at h2
      · rename_i hij
        obtain ⟨k1, hk1, h3⟩ := List.mem_flatMap.mp h2
        have hk1lt : k1 < 8 := List.mem_range.mp hk1
        split at h3
        · rename_i hdot1
          obtain ⟨k2, hk2, h4⟩ := List.mem_flatMap.mp h3
          have hk2lt : k2 < 8 := List.mem_range.mp hk2
          split at h4
          · rename_i hdot2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
            subst h4
            rw [evalClause_iff]
            cases ha1 : α (8 * i + k1)
            · refine ⟨negLit (8 * i + k1), List.mem_cons_self, ?_⟩
              rw [evalLit_negLit, ha1]; rfl
            · cases ha2 : α (8 * j + k2)
              · refine ⟨negLit (8 * j + k2), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
                rw [evalLit_negLit, ha2]; rfl
              · exfalso
                rw [hα_ik i hilt k1 hk1lt, decide_eq_true_eq] at ha1
                rw [hα_ik j hjlt k2 hk2lt, decide_eq_true_eq] at ha2
                rw [ha1] at hdot1; rw [ha2] at hdot2
                exact hconf i hilt j hjlt hij ⟨hdot1, hdot2⟩
          · cases h4
        · cases h3
      · cases h2
  exact lrat_unsat_sound 96 (orbitCNF nodes) steps hcheck α hsat

/-- Pure algebraic `GL(4, 2)` basis extension (ZERO `decide` over 4,096 triples!). -/
private theorem exists_not_in_natList16 (S : List Nat) (hS : S.length < 16) :
    ∃ y : Fin 16, y.val ∉ S := by
  cases hrem : (List.finRange 16).filter (fun y => !(S.elem y.val)) with
  | nil =>
    exfalso
    have hsub : ((List.finRange 16).map Fin.val) ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hf := List.filter_eq_nil_iff.mp hrem y hy
      cases hel : S.elem y.val
      · simp at hf; exact hf
      · exact List.mem_of_elem_eq_true hel
    have hnd : ((List.finRange 16).map Fin.val).Nodup :=
      nodup_map_inj' (fun _ _ h => Fin.ext h) _ (List.nodup_finRange 16)
    have hle := hnd.length_le_of_subset hsub
    rw [List.length_map, List.length_finRange] at hle; omega
  | cons y _ =>
    have hmy := List.mem_filter.mp (by rw [hrem]; exact List.mem_cons_self)
    refine ⟨y, fun hm => ?_⟩
    have he := List.elem_eq_true_of_mem hm; have h2 := hmy.2; rw [he] at h2; cases h2

private theorem gl4_2_basis_extension (a b d : Fin 16)
    (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0) (hd0 : d.val ≠ 0)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ v0 v1 v2 v3 : Fin 16,
      (∀ x : Fin 16, (linMap4 v0 v1 v2 v3 x).val = 0 → x.val = 0) ∧
      linMap4 v0 v1 v2 v3 ⟨1, by decide⟩ = a ∧
      linMap4 v0 v1 v2 v3 ⟨2, by decide⟩ = b ∧
      (if d.val = a.val ^^^ b.val
       then linMap4 v0 v1 v2 v3 ⟨3, by decide⟩ = d
       else linMap4 v0 v1 v2 v3 ⟨4, by decide⟩ = d) := by
  have hab_nz : a.val ^^^ b.val ≠ 0 := fun h => hab (Fin.ext (xor_eq_zero_iff'.mp h))
  have hker_of_indep : ∀ (v2 v3 : Fin 16),
      v2.val ∉ [0, a.val, b.val, a.val ^^^ b.val] →
      v3.val ∉ [0, a.val, b.val, a.val ^^^ b.val,
                v2.val, a.val ^^^ v2.val, b.val ^^^ v2.val, a.val ^^^ b.val ^^^ v2.val] →
      ∀ x : Fin 16, (linMap4 a b v2 v3 x).val = 0 → x.val = 0 := by
    intro v2 v3 hv2 hv3 x hx0
    have hxs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
               x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨
               x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨
               x.val = 12 ∨ x.val = 13 ∨ x.val = 14 ∨ x.val = 15 := by omega
    rcases hxs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact h
    · have : x = ⟨1, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ 0 ^^^ 0 ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero] at hx0
      exact absurd hx0 ha0
    · have : x = ⟨2, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ b.val ^^^ 0 ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero, Nat.zero_xor] at hx0
      exact absurd hx0 hb0
    · have : x = ⟨3, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ b.val ^^^ 0 ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero] at hx0
      exact absurd hx0 hab_nz
    · have : x = ⟨4, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ 0 ^^^ v2.val ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero, Nat.zero_xor] at hx0
      exact absurd (by simp [hx0]) hv2
    · have : x = ⟨5, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ 0 ^^^ v2.val ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero] at hx0
      have hv : v2.val = a.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv2
    · have : x = ⟨6, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ b.val ^^^ v2.val ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero, Nat.zero_xor] at hx0
      have hv : v2.val = b.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv2
    · have : x = ⟨7, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ b.val ^^^ v2.val ^^^ 0 = 0 at hx0; simp only [Nat.xor_zero] at hx0
      have hv : v2.val = a.val ^^^ b.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv2
    · have : x = ⟨8, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ 0 ^^^ 0 ^^^ v3.val = 0 at hx0; simp only [Nat.zero_xor] at hx0
      exact absurd (by simp [hx0]) hv3
    · have : x = ⟨9, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ 0 ^^^ 0 ^^^ v3.val = 0 at hx0; simp only [Nat.xor_zero] at hx0
      have hv : v3.val = a.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
    · have : x = ⟨10, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ b.val ^^^ 0 ^^^ v3.val = 0 at hx0; simp only [Nat.xor_zero, Nat.zero_xor] at hx0
      have hv : v3.val = b.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
    · have : x = ⟨11, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ b.val ^^^ 0 ^^^ v3.val = 0 at hx0; simp only [Nat.xor_zero] at hx0
      have hv : v3.val = a.val ^^^ b.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
    · have : x = ⟨12, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ 0 ^^^ v2.val ^^^ v3.val = 0 at hx0; simp only [Nat.zero_xor] at hx0
      have hv : v3.val = v2.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
    · have : x = ⟨13, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ 0 ^^^ v2.val ^^^ v3.val = 0 at hx0; simp only [Nat.xor_zero] at hx0
      have hv : v3.val = a.val ^^^ v2.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
    · have : x = ⟨14, by decide⟩ := Fin.ext h; subst this
      change 0 ^^^ b.val ^^^ v2.val ^^^ v3.val = 0 at hx0; simp only [Nat.zero_xor] at hx0
      have hv : v3.val = b.val ^^^ v2.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
    · have : x = ⟨15, by decide⟩ := Fin.ext h; subst this
      change a.val ^^^ b.val ^^^ v2.val ^^^ v3.val = 0 at hx0
      have hv : v3.val = a.val ^^^ b.val ^^^ v2.val := (xor_eq_zero_iff'.mp hx0).symm
      exact absurd (by simp [hv]) hv3
  by_cases hcol : d.val = a.val ^^^ b.val
  · obtain ⟨v2, hv2⟩ := exists_not_in_natList16 [0, a.val, b.val, a.val ^^^ b.val] (by simp)
    obtain ⟨v3, hv3⟩ := exists_not_in_natList16
      [0, a.val, b.val, a.val ^^^ b.val, v2.val, a.val ^^^ v2.val, b.val ^^^ v2.val, a.val ^^^ b.val ^^^ v2.val] (by simp)
    refine ⟨a, b, v2, v3, hker_of_indep v2 v3 hv2 hv3,
      Fin.ext (by change a.val ^^^ 0 ^^^ 0 ^^^ 0 = a.val; simp),
      Fin.ext (by change 0 ^^^ b.val ^^^ 0 ^^^ 0 = b.val; simp), ?_⟩
    simp only [hcol, ↓reduceIte]
    exact Fin.ext (by change a.val ^^^ b.val ^^^ 0 ^^^ 0 = d.val; simp [hcol])
  · have hd_not : d.val ∉ [0, a.val, b.val, a.val ^^^ b.val] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h)
      · exact hd0 h
      · exact had (Fin.ext h.symm)
      · exact hbd (Fin.ext h.symm)
      · exact hcol h
    obtain ⟨v3, hv3⟩ := exists_not_in_natList16
      [0, a.val, b.val, a.val ^^^ b.val, d.val, a.val ^^^ d.val, b.val ^^^ d.val, a.val ^^^ b.val ^^^ d.val] (by simp)
    refine ⟨a, b, d, v3, hker_of_indep d v3 hd_not hv3,
      Fin.ext (by change a.val ^^^ 0 ^^^ 0 ^^^ 0 = a.val; simp),
      Fin.ext (by change 0 ^^^ b.val ^^^ 0 ^^^ 0 = b.val; simp), ?_⟩
    simp only [hcol, ↓reduceIte]
    exact Fin.ext (by change 0 ^^^ 0 ^^^ d.val ^^^ 0 = d.val; simp)

/-- **Sharp `GL(4, 2)` 2-Orbit Reduction + LRAT Theorem (`heavy_hyperplane_f2_4_le_11`)**:
    In `F_2^4 \ {0}`, any subset `H` admitting skew hyperplanes `φ_c` (`⟨φ_c, c⟩ = 1`,
    no mutual `⟨φ_{c1}, c2⟩ = ⟨φ_{c2}, c1⟩ = 1`) has size `|H| ≤ 11`! -/
theorem heavy_hyperplane_f2_4_le_11 (H : Fin 16 → Bool) (hH0 : H ⟨0, by decide⟩ = false)
    (φ : Fin 16 → Fin 16)
    (hdiag : ∀ c : Fin 16, H c = true → parityDot 4 (φ c).val c.val = true)
    (hconf : ∀ c1 c2 : Fin 16, H c1 = true → H c2 = true → c1 ≠ c2 →
      ¬ (parityDot 4 (φ c1).val c2.val = true ∧ parityDot 4 (φ c2).val c1.val = true)) :
    subsetCard H ≤ 11 := by
  apply Classical.byContradiction; intro hgt
  -- Collect missing nonzero elements `M = {c ≠ 0 : H c = false}`; since `|H| ≥ 12`, `|M| ≤ 3`
  let nz := (List.finRange 16).filter (fun c => decide (c.val ≠ 0))
  let M := nz.filter (fun c => !(H c))
  have hM_nd : M.Nodup := nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16))
  have hM_le3 : M.length ≤ 3 := by
    have hsp := sumN_filter_split (fun _ => 1) H nz
    rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one] at hsp
    have hnz_len : nz.length = 15 := by decide
    have hH_eq : (nz.filter H).length = subsetCard H := by
      have hp : (nz.filter H).Perm ((List.finRange 16).filter H) :=
        (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16)))
          (nodup_filter' _ _ (List.nodup_finRange 16))).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · exact fun h => h.2
          · intro hHx; refine ⟨fun hx0 => ?_, hHx⟩
            have heq : x = ⟨0, by decide⟩ := Fin.ext hx0
            rw [heq, hH0] at hHx; cases hHx
      exact hp.length_eq
    change nz.length = (nz.filter H).length + M.length at hsp
    omega
  -- Pad M to 3 distinct nonzero elements `a, b, d` such that every `c ∈ nz \ {a, b, d}` satisfies `H c = true`
  have hex3 : ∃ a b d : Fin 16,
      a.val ≠ 0 ∧ b.val ≠ 0 ∧ d.val ≠ 0 ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      ∀ x : Fin 16, x.val ≠ 0 → x ≠ a → x ≠ b → x ≠ d → H x = true := by
    have hpick : ∀ (S : List (Fin 16)), S.length ≤ 3 → ∃ y : Fin 16, y.val ≠ 0 ∧ y ∉ S := by
      intro S hS
      cases hrem : nz.filter (fun y => !(S.elem y)) with
      | nil =>
        exfalso
        have hsub : nz ⊆ S := by
          intro y hy
          have hf := List.filter_eq_nil_iff.mp hrem y hy
          cases hel : S.elem y
          · simp at hf; exact hf
          · exact List.mem_of_elem_eq_true hel
        have hle : nz.length ≤ S.length := (nodup_filter' _ _ (List.nodup_finRange 16)).length_le_of_subset hsub
        have hnz15 : nz.length = 15 := by decide
        omega
      | cons y _ =>
        have hmy := List.mem_filter.mp (by rw [hrem]; exact List.mem_cons_self)
        have hynz : y.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp hmy.1).2
        have hynot : y ∉ S := fun hm => by
          have he := List.elem_eq_true_of_mem hm; have h2 := hmy.2; rw [he] at h2; cases h2
        exact ⟨y, hynz, hynot⟩
    have hM_nz : ∀ x ∈ M, x.val ≠ 0 := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2
    have hH_outside : ∀ x : Fin 16, x.val ≠ 0 → x ∉ M → H x = true := by
      intro x hx0 hxM
      cases hHx : H x
      · exfalso; apply hxM
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx0⟩, by simp [hHx]⟩
      · rfl
    cases hMe : M with
    | nil =>
      refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
        by decide, by decide, by decide, by decide, by decide, by decide,
        fun x hx0 _ _ _ => hH_outside x hx0 (by rw [hMe]; simp)⟩
    | cons a r1 =>
      have ha0 := hM_nz a (by rw [hMe]; exact List.mem_cons_self)
      cases r1 with
      | nil =>
        obtain ⟨b, hb0, hba⟩ := hpick [a] (by simp)
        obtain ⟨d, hd0, hdba⟩ := hpick [a, b] (by simp)
        have hab : a ≠ b := fun h => hba (by simp [h])
        have had : a ≠ d := fun h => hdba (by simp [h])
        have hbd : b ≠ d := fun h => hdba (by simp [h])
        exact ⟨a, b, d, ha0, hb0, hd0, hab, had, hbd, fun x hx0 hxa _ _ =>
          hH_outside x hx0 (by rw [hMe]; simp [hxa])⟩
      | cons b r2 =>
        have hb0 := hM_nz b (by rw [hMe]; simp)
        have hab : a ≠ b := by
          rw [hMe, List.nodup_cons] at hM_nd; exact fun h => hM_nd.1 (by simp [h])
        cases r2 with
        | nil =>
          obtain ⟨d, hd0, hdba⟩ := hpick [a, b] (by simp)
          have had : a ≠ d := fun h => hdba (by simp [h])
          have hbd : b ≠ d := fun h => hdba (by simp [h])
          exact ⟨a, b, d, ha0, hb0, hd0, hab, had, hbd, fun x hx0 hxa hxb _ =>
            hH_outside x hx0 (by rw [hMe]; simp [hxa, hxb])⟩
        | cons d r3 =>
          cases r3 with
          | cons _ _ => rw [hMe] at hM_le3; simp at hM_le3
          | nil =>
            have hd0 := hM_nz d (by rw [hMe]; simp)
            rw [hMe, List.nodup_cons, List.nodup_cons] at hM_nd
            have had : a ≠ d := fun h => hM_nd.1 (by simp [h])
            have hbd : b ≠ d := fun h => hM_nd.2.1 (by simp [h])
            exact ⟨a, b, d, ha0, hb0, hd0, hab, had, hbd, fun x hx0 hxa hxb hxd =>
              hH_outside x hx0 (by rw [hMe]; simp [hxa, hxb, hxd])⟩
  obtain ⟨a, b, d, ha0, hb0, hd0, hab, had, hbd, hHcov⟩ := hex3
  obtain ⟨v0, v1, v2, v3, hker, hT1, hT2, hT34⟩ := gl4_2_basis_extension a b d ha0 hb0 hd0 hab had hbd
  have hinj := linMap4_inj_of_ker hker
  let φ' : Fin 16 → Fin 16 := fun x => linMap4T v0 v1 v2 v3 (φ (linMap4 v0 v1 v2 v3 x))
  by_cases hcol : d.val = a.val ^^^ b.val
  · simp only [hcol, ↓reduceIte] at hT34
    have hT3 : linMap4 v0 v1 v2 v3 ⟨3, by decide⟩ = d := hT34
    have hHmap : ∀ i (hi : i < 12), H (linMap4 v0 v1 v2 v3 ⟨nodesOrbitA.getD i 0, by
        have : nodesOrbitA.getD i 0 < 16 := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact this⟩) = true := by
      intro i hi
      let x : Fin 16 := ⟨nodesOrbitA.getD i 0, by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide⟩
      have hxge4 : 4 ≤ x.val := by
        dsimp [x]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      apply hHcov
      · intro h0; have := hker x h0; omega
      · intro heq; rw [← hT1] at heq; have h1 : x.val = 1 := congrArg Fin.val (hinj _ _ heq); omega
      · intro heq; rw [← hT2] at heq; have h2 : x.val = 2 := congrArg Fin.val (hinj _ _ heq); omega
      · intro heq; rw [← hT3] at heq; have h3 : x.val = 3 := congrArg Fin.val (hinj _ _ heq); omega
    apply orbitCNF_unsat_of_lrat nodesOrbitA lratStepsOrbitA
      (fun i hi => by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      check_lrat_orbitA φ'
    · intro i hi
      dsimp only [φ']
      have hi16 : nodesOrbitA.getD i 0 < 16 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change parityDot 4 (linMap4T v0 v1 v2 v3 _).val (⟨nodesOrbitA.getD i 0, hi16⟩ : Fin 16).val = true
      rw [linMap4_adjoint]
      exact hdiag _ (hHmap i hi)
    · intro i hi j hj hij ⟨h1, h2⟩
      dsimp only [φ'] at h1 h2
      have hi16 : nodesOrbitA.getD i 0 < 16 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hj16 : nodesOrbitA.getD j 0 < 16 := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change parityDot 4 (linMap4T v0 v1 v2 v3 _).val (⟨nodesOrbitA.getD j 0, hj16⟩ : Fin 16).val = true at h1
      change parityDot 4 (linMap4T v0 v1 v2 v3 _).val (⟨nodesOrbitA.getD i 0, hi16⟩ : Fin 16).val = true at h2
      rw [linMap4_adjoint] at h1 h2
      have hne_idx : (⟨nodesOrbitA.getD i 0, hi16⟩ : Fin 16) ≠ ⟨nodesOrbitA.getD j 0, hj16⟩ := by
        intro heq
        have hchkND : ((List.range 12).all fun i => (List.range 12).all fun j =>
            decide (i < j → nodesOrbitA.getD i 0 ≠ nodesOrbitA.getD j 0)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchkND i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) hij (congrArg Fin.val heq)
      exact hconf _ _ (hHmap i hi) (hHmap j hj) (fun heq => hne_idx (hinj _ _ heq)) ⟨h1, h2⟩
  · simp only [hcol, ↓reduceIte] at hT34
    have hT4 : linMap4 v0 v1 v2 v3 ⟨4, by decide⟩ = d := hT34
    have hHmap : ∀ i (hi : i < 12), H (linMap4 v0 v1 v2 v3 ⟨nodesOrbitB.getD i 0, by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide⟩) = true := by
      intro i hi
      let x : Fin 16 := ⟨nodesOrbitB.getD i 0, by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide⟩
      have hxok : x.val ≠ 0 ∧ x.val ≠ 1 ∧ x.val ≠ 2 ∧ x.val ≠ 4 := by
        dsimp [x]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      apply hHcov
      · intro h0; exact hxok.1 (hker x h0)
      · intro heq; rw [← hT1] at heq; exact hxok.2.1 (congrArg Fin.val (hinj _ _ heq))
      · intro heq; rw [← hT2] at heq; exact hxok.2.2.1 (congrArg Fin.val (hinj _ _ heq))
      · intro heq; rw [← hT4] at heq; exact hxok.2.2.2 (congrArg Fin.val (hinj _ _ heq))
    apply orbitCNF_unsat_of_lrat nodesOrbitB lratStepsOrbitB
      (fun i hi => by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      check_lrat_orbitB φ'
    · intro i hi
      dsimp only [φ']
      have hi16 : nodesOrbitB.getD i 0 < 16 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change parityDot 4 (linMap4T v0 v1 v2 v3 _).val (⟨nodesOrbitB.getD i 0, hi16⟩ : Fin 16).val = true
      rw [linMap4_adjoint]
      exact hdiag _ (hHmap i hi)
    · intro i hi j hj hij ⟨h1, h2⟩
      dsimp only [φ'] at h1 h2
      have hi16 : nodesOrbitB.getD i 0 < 16 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hj16 : nodesOrbitB.getD j 0 < 16 := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      change parityDot 4 (linMap4T v0 v1 v2 v3 _).val (⟨nodesOrbitB.getD j 0, hj16⟩ : Fin 16).val = true at h1
      change parityDot 4 (linMap4T v0 v1 v2 v3 _).val (⟨nodesOrbitB.getD i 0, hi16⟩ : Fin 16).val = true at h2
      rw [linMap4_adjoint] at h1 h2
      have hne_idx : (⟨nodesOrbitB.getD i 0, hi16⟩ : Fin 16) ≠ ⟨nodesOrbitB.getD j 0, hj16⟩ := by
        intro heq
        have hchkND : ((List.range 12).all fun i => (List.range 12).all fun j =>
            decide (i < j → nodesOrbitB.getD i 0 ≠ nodesOrbitB.getD j 0)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchkND i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) hij (congrArg Fin.val heq)
      exact hconf _ _ (hHmap i hi) (hHmap j hj) (fun heq => hne_idx (hinj _ _ heq)) ⟨h1, h2⟩

/-- **Sharp Heavy-Fiber Ceiling on `Z_4^4` (`z4Pow4_heavy_card_le_124`)**:
    Any 4-AP-free subset `S ⊆ (Z/4Z)^4` having at least one heavy fiber (`|F_{c0}| ≥ 9`)
    satisfies `|S| ≤ 16 + 11 * 8 + 4 * 5 = 124 < 128`! -/
theorem z4Pow4_heavy_card_le_124 {S : Fin 256 → Bool} (hfree : (Z4Pow 4).AP4Free S)
    {c0 : Fin 16} (hc0 : 9 ≤ subsetCard (sliceAt 4 S c0)) :
    subsetCard S ≤ 124 := by
  let e0 := z4Pack' 4 c0.val 0 c0.isLt (by decide)
  let T : Fin 256 → Bool := fun x => S ((Z4Pow 4).mul e0 x)
  have ⟨hTfree, hTcard⟩ := z4Pow_leftMul_pres' e0 hfree
  rw [← hTcard]
  have hT0_heavy : 9 ≤ subsetCard (sliceAt 4 T ⟨0, by decide⟩) := by
    have hsame : sliceAt 4 T ⟨0, by decide⟩ = sliceAt 4 S c0 := by
      funext v; simp only [sliceAt_eq', T, e0]
      rw [z4Pow_mul_pack']; congr 1
      apply z4Pack'_ext
      · exact Nat.xor_zero _
      · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
    rw [hsame]; exact hc0
  have hTc_av : ∀ c : Fin 16, c.val ≠ 0 → avoidsDir 4 (sliceAt 4 T c) c = true := by
    intro c hc0'
    have hne0 : (⟨0, by decide⟩ : Fin 16) ≠ c := fun h => hc0' (congrArg Fin.val h).symm
    have hcr := ap4Free_avoids_cross hTfree hne0
    have hd_eq : (⟨0 ^^^ c.val, xor_lt16 (by decide) c.isLt⟩ : Fin 16) = c :=
      Fin.ext (Nat.zero_xor c.val)
    rw [hd_eq] at hcr
    rcases hcr with h0 | hc
    · exfalso; have hb := card_le_half_of_avoids (sliceAt 4 T ⟨0, by decide⟩) c h0; omega
    · exact hc
  have hTc_le8 : ∀ c : Fin 16, c.val ≠ 0 → subsetCard (sliceAt 4 T c) ≤ 8 := by
    intro c hc0'; have hb := card_le_half_of_avoids (sliceAt 4 T c) c (hTc_av c hc0'); omega
  let H : Fin 16 → Bool := fun c => decide (c.val ≠ 0 ∧ 6 ≤ subsetCard (sliceAt 4 T c))
  have hH0 : H ⟨0, by decide⟩ = false := by simp [H]
  have hExPhi : ∀ c : Fin 16,
      ∃ φ : Fin 16, H c = true →
        ∀ d : Fin 16, avoidsDir 4 (sliceAt 4 T c) d = true → parityDot 4 φ.val d.val = true := by
    intro c
    by_cases hc : H c = true
    · obtain ⟨φ, _, hφ⟩ := clebsch_dichotomy_f2_4 (sliceAt 4 T c) (of_decide_eq_true hc).2
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨⟨0, by decide⟩, fun h => absurd h hc⟩
  let φFn : Fin 16 → Fin 16 := fun c => Classical.choose (hExPhi c)
  have hφSpec : ∀ c : Fin 16, H c = true →
      ∀ d : Fin 16, avoidsDir 4 (sliceAt 4 T c) d = true → parityDot 4 (φFn c).val d.val = true :=
    fun c => Classical.choose_spec (hExPhi c)
  have hH_le11 : subsetCard H ≤ 11 := by
    apply heavy_hyperplane_f2_4_le_11 H hH0 φFn
    · intro c hc; exact hφSpec c hc c (hTc_av c (of_decide_eq_true hc).1)
    · intro c1 c2 hc1 hc2 hne ⟨h1, h2⟩
      have hd1 := hφSpec c1 hc1 c1 (hTc_av c1 (of_decide_eq_true hc1).1)
      have hd2 := hφSpec c2 hc2 c2 (hTc_av c2 (of_decide_eq_true hc2).1)
      rcases ap4Free_avoids_cross hTfree hne with hav1 | hav2
      · have hdot := hφSpec c1 hc1 _ hav1
        rw [parityDot_xor_right, hd1, h1] at hdot; cases hdot
      · have hdot := hφSpec c2 hc2 _ hav2
        rw [parityDot_xor_right, h2, hd2] at hdot; cases hdot
  -- Sum over all 16 fibers: c = 0 (≤ 16), c ∈ H (≤ 8 each), c ≠ 0 & c ∉ H (≤ 5 each)
  change subsetCard T ≤ 124
  rw [subsetCard_eq_sumN_slices 4 T]
  let nz := (List.finRange 16).filter (fun c => decide (c.val ≠ 0))
  have hsplit0 := sumN_filter_split (fun c => subsetCard (sliceAt 4 T c)) (fun c => decide (c.val ≠ 0)) (List.finRange 16)
  have hzero_list : ((List.finRange 16).filter (fun c => !(decide (c.val ≠ 0)))) = [⟨0, by decide⟩] := by decide
  have hzero_sum : sumN (fun c => subsetCard (sliceAt 4 T c))
      ((List.finRange 16).filter (fun c => !(decide (c.val ≠ 0)))) ≤ 16 := by
    rw [hzero_list]; simp only [sumN, Nat.add_zero]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hsplitH := sumN_filter_split (fun c => subsetCard (sliceAt 4 T c)) H nz
  have hH_perm : (nz.filter H).Perm ((List.finRange 16).filter H) :=
    (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange 16)))
      (nodup_filter' _ _ (List.nodup_finRange 16))).mpr fun x => by
      simp only [H, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hH_sum : sumN (fun c => subsetCard (sliceAt 4 T c)) (nz.filter H) ≤ subsetCard H * 8 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 4 T c)) (fun _ => 8) (nz.filter H) (fun c hc =>
      hTc_le8 c (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hc).1).2))
    rw [sumN_const, hH_perm.length_eq] at hle; exact hle
  have hrem_len : (nz.filter (fun c => !(H c))).length = 15 - subsetCard H := by
    have hsp := sumN_filter_split (fun _ => 1) H nz
    rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, hH_perm.length_eq] at hsp
    have hnz15 : nz.length = 15 := by decide
    have h1 : nz.length = subsetCard H + (nz.filter (fun c => !(H c))).length := hsp
    omega
  have hrem_sum : sumN (fun c => subsetCard (sliceAt 4 T c)) (nz.filter (fun c => !(H c))) ≤ (15 - subsetCard H) * 5 := by
    have hle := sumN_le (fun c => subsetCard (sliceAt 4 T c)) (fun _ => 5) (nz.filter (fun c => !(H c))) (fun c hc => by
      have h1 := List.mem_filter.mp hc
      have hc0' : c.val ≠ 0 := of_decide_eq_true (List.mem_filter.mp h1.1).2
      apply Classical.byContradiction; intro hgt
      have hHt : H c = true := decide_eq_true ⟨hc0', by omega⟩
      have hf := h1.2; rw [hHt] at hf; cases hf)
    rw [sumN_const, hrem_len] at hle; exact hle
  change sumN (fun c => subsetCard (sliceAt 4 T c)) (List.finRange 16) ≤ 124
  rw [hsplit0, show (List.finRange 16).filter (fun c => decide (c.val ≠ 0)) = nz from rfl, hsplitH]
  have hcomb : sumN (fun c => subsetCard (sliceAt 4 T c)) (nz.filter H) +
      sumN (fun c => subsetCard (sliceAt 4 T c)) (nz.filter (fun c => !(H c))) +
      sumN (fun c => subsetCard (sliceAt 4 T c)) ((List.finRange 16).filter (fun c => !(decide (c.val ≠ 0)))) ≤
      subsetCard H * 8 + (15 - subsetCard H) * 5 + 16 :=
    Nat.add_le_add (Nat.add_le_add hH_sum hrem_sum) hzero_sum
  have h124 : subsetCard H * 8 + (15 - subsetCard H) * 5 + 16 ≤ 124 := by omega
  exact Nat.le_trans hcomb h124

/-- **Exact Upper Bound `α_4((Z/4Z)^4) ≤ 128` (`upper_Z4Pow4_128`)**. -/
theorem upper_Z4Pow4_128 : (Z4Pow 4).UpperBound 128 := by
  intro S hfree
  by_cases hheavy : ∃ c0 : Fin 16, 9 ≤ subsetCard (sliceAt 4 S c0)
  · obtain ⟨c0, hc0⟩ := hheavy
    have := z4Pow4_heavy_card_le_124 hfree hc0
    omega
  · rw [subsetCard_eq_sumN_slices 4 S]
    have hle := sumN_le (fun c => subsetCard (sliceAt 4 S c)) (fun _ => 8) (List.finRange 16)
      (fun c _ => by
        apply Classical.byContradiction; intro hgt
        exact hheavy ⟨c, by omega⟩)
    rw [sumN_const, List.length_finRange] at hle
    exact hle

/-- Palindromic 16-hyperplane table achieving `|S| = 128` in `(Z/4Z)^4` with zero 4-APs. -/
def phiTab128 (c : Fin 16) : Nat :=
  match c.val with
  | 0  => 8  | 1  => 1  | 2  => 7  | 3  => 2
  | 4  => 13 | 5  => 14 | 6  => 11 | 7  => 4
  | 8  => 4  | 9  => 11 | 10 => 14 | 11 => 13
  | 12 => 2  | 13 => 7  | 14 => 1  | _  => 8

/-- Explicit 128-element 4-AP-free subset of `(Z/4Z)^4`. -/
def z4Pow4Witness128 : Fin (2 ^ 4 * 2 ^ 4) → Bool :=
  fun x => parityDot 4 (phiTab128 ⟨z4C' 4 x, z4C'_lt 4 x⟩) (z4V' 4 x)

private theorem phiTab128_cross :
    ((List.finRange 16).all fun c1 => (List.finRange 16).all fun c2 =>
      decide (c1 ≠ c2 →
        parityDot 4 (phiTab128 c1) (c1.val ^^^ c2.val) = true ∨
        parityDot 4 (phiTab128 c2) (c1.val ^^^ c2.val) = true)) = true := by decide

private theorem phiTab128_fiber_card :
    ((List.finRange 16).all fun c =>
      decide (subsetCard (sliceAt 4 z4Pow4Witness128 c) = 8)) = true := by decide

/-- **Exact Lower Bound `α_4((Z/4Z)^4) ≥ 128` (`lower_Z4Pow4_128`)**. -/
theorem lower_Z4Pow4_128 : (Z4Pow 4).LowerBound 128 := by
  refine ⟨z4Pow4Witness128, ?_, ?_⟩
  · intro ⟨a, g, m0, m1, m2, m3, d01, d02, _, _, _, _⟩
    let c1 : Fin 16 := ⟨z4C' 4 a, z4C'_lt 4 a⟩
    let v1 : Fin 16 := ⟨z4V' 4 a, z4V'_lt 4 a⟩
    let cg : Fin 16 := ⟨z4C' 4 g, z4C'_lt 4 g⟩
    let vg : Fin 16 := ⟨z4V' 4 g, z4V'_lt 4 g⟩
    have ha_eta : a = z4Pack' 4 c1.val v1.val c1.isLt v1.isLt := (z4Pack'_eta 4 a).symm
    have hg_eta : g = z4Pack' 4 cg.val vg.val cg.isLt vg.isLt := (z4Pack'_eta 4 g).symm
    have hgg : (Z4Pow 4).mul g g = z4Pack' 4 0 cg.val (by decide) cg.isLt := by
      rw [hg_eta, z4Pow_mul_pack']
      apply z4Pack'_ext
      · exact xor_self' cg.val
      · rw [xor_self', Nat.zero_xor, Nat.and_self]
    by_cases hcg0 : cg.val = 0
    · apply d02
      rw [(Z4Pow 4).mul_assoc, hgg, ha_eta, z4Pow_mul_pack']
      apply z4Pack'_ext
      · rw [Nat.xor_zero]
      · rw [hcg0, Nat.xor_zero, Nat.and_zero, Nat.xor_zero]
    · let c2 : Fin 16 := ⟨c1.val ^^^ cg.val, xor_lt16 c1.isLt cg.isLt⟩
      have hc12 : c1 ≠ c2 := fun heq => hcg0 (by
        have hv := congrArg Fin.val heq
        exact (xor_cancel_left' (c := c1.val) (a := 0) (b := cg.val) (by rw [Nat.xor_zero]; exact hv)).symm)
      have hxor12 : c1.val ^^^ c2.val = cg.val := xor_invol_left' cg.val c1.val
      have hcross := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp phiTab128_cross c1 (List.mem_finRange c1)) c2 (List.mem_finRange c2)) hc12
      rw [hxor12] at hcross
      have ht2 : (Z4Pow 4).mul ((Z4Pow 4).mul a g) g =
          z4Pack' 4 c1.val (v1.val ^^^ cg.val) c1.isLt (xor_lt16 v1.isLt cg.isLt) := by
        rw [(Z4Pow 4).mul_assoc, hgg, ha_eta, z4Pow_mul_pack']
        apply z4Pack'_ext
        · exact Nat.xor_zero _
        · rw [Nat.and_zero, Nat.xor_zero]
      let a1 := (Z4Pow 4).mul a g
      have ha1_c : z4C' 4 a1 = c2.val := by
        dsimp only [a1]; rw [ha_eta, hg_eta, z4Pow_mul_pack', z4C'_pack]
      have ht3 : (Z4Pow 4).mul ((Z4Pow 4).mul ((Z4Pow 4).mul a g) g) g =
          z4Pack' 4 c2.val (z4V' 4 a1 ^^^ cg.val) c2.isLt (xor_lt16 (z4V'_lt 4 a1) cg.isLt) := by
        change (Z4Pow 4).mul ((Z4Pow 4).mul a1 g) g = _
        rw [(Z4Pow 4).mul_assoc, hgg]
        have ha1_eta : a1 = z4Pack' 4 c2.val (z4V' 4 a1) c2.isLt (z4V'_lt 4 a1) :=
          (z4Pack'_eta 4 a1).symm.trans (z4Pack'_ext ha1_c rfl)
        calc (Z4Pow 4).mul a1 (z4Pack' 4 0 cg.val (by decide) cg.isLt)
            = (Z4Pow 4).mul (z4Pack' 4 c2.val (z4V' 4 a1) c2.isLt (z4V'_lt 4 a1))
                (z4Pack' 4 0 cg.val (by decide) cg.isLt) := by rw [← ha1_eta]
          _ = z4Pack' 4 (c2.val ^^^ 0) (z4V' 4 a1 ^^^ cg.val ^^^ (c2.val &&& 0)) _ _ := z4Pow_mul_pack' 4 _ _ _ _ _ _ _ _
          _ = z4Pack' 4 c2.val (z4V' 4 a1 ^^^ cg.val) c2.isLt (xor_lt16 (z4V'_lt 4 a1) cg.isLt) := by
                apply z4Pack'_ext
                · exact Nat.xor_zero _
                · rw [Nat.and_zero, Nat.xor_zero]
      rcases hcross with h1 | h2
      · rw [ht2] at m2
        dsimp only [z4Pow4Witness128] at m0 m2
        have hc1_eq : (⟨z4C' 4 (z4Pack' 4 c1.val (v1.val ^^^ cg.val) c1.isLt (xor_lt16 v1.isLt cg.isLt)),
            z4C'_lt 4 _⟩ : Fin 16) = c1 := Fin.ext (z4C'_pack 4 _ _ _ _)
        rw [hc1_eq, z4V'_pack, parityDot_xor_right, h1] at m2
        change parityDot 4 (phiTab128 c1) v1.val = true at m0
        rw [m0] at m2; cases m2
      · rw [ht3] at m3
        dsimp only [z4Pow4Witness128] at m1 m3
        have h1eq : (⟨z4C' 4 a1, z4C'_lt 4 a1⟩ : Fin 16) = c2 := Fin.ext ha1_c
        change parityDot 4 (phiTab128 ⟨z4C' 4 a1, z4C'_lt 4 a1⟩) (z4V' 4 a1) = true at m1
        rw [h1eq] at m1
        have hc2_eq : (⟨z4C' 4 (z4Pack' 4 c2.val (z4V' 4 a1 ^^^ cg.val) c2.isLt (xor_lt16 (z4V'_lt 4 a1) cg.isLt)),
            z4C'_lt 4 _⟩ : Fin 16) = c2 := Fin.ext (z4C'_pack 4 _ _ _ _)
        rw [hc2_eq, z4V'_pack, parityDot_xor_right, h2, m1] at m3
        cases m3
  · rw [subsetCard_eq_sumN_slices 4 z4Pow4Witness128]
    have h8 : ∀ c ∈ List.finRange (2 ^ 4), subsetCard (sliceAt 4 z4Pow4Witness128 c) = 8 :=
      fun c hc => of_decide_eq_true (List.all_eq_true.mp phiTab128_fiber_card c hc)
    have hle1 := sumN_le (fun c => subsetCard (sliceAt 4 z4Pow4Witness128 c)) (fun _ => 8)
      (List.finRange (2 ^ 4)) (fun c hc => by rw [h8 c hc]; exact Nat.le_refl 8)
    have hle2 := sumN_le (fun _ => 8) (fun c => subsetCard (sliceAt 4 z4Pow4Witness128 c))
      (List.finRange (2 ^ 4)) (fun c hc => by rw [h8 c hc]; exact Nat.le_refl 8)
    rw [sumN_const, List.length_finRange] at hle1 hle2
    omega

/-- **EXACT CLOSURE OF `Q13`: `α_4((Z/4Z)^4) = 128` (`exact_Z4Pow4_128`)**! -/
theorem exact_Z4Pow4_128 : (Z4Pow 4).ExactMax 128 :=
  ⟨lower_Z4Pow4_128, upper_Z4Pow4_128⟩

/-- **Balanced Extremal Rigidity of `(Z/4Z)^4` (`z4Pow4_extremal_balanced`)**:
    EVERY 128-element 4-AP-free subset of `(Z/4Z)^4` has EXACTLY `8` elements in EVERY
    single one of the 16 fibers (zero heavy fibers possible since any heavy fiber forces `|S| ≤ 124`). -/
theorem z4Pow4_extremal_balanced {S : Fin 256 → Bool}
    (hfree : (Z4Pow 4).AP4Free S) (hcard : subsetCard S = 128) :
    ∀ c : Fin 16, subsetCard (sliceAt 4 S c) = 8 := by
  have hall_le8 : ∀ c ∈ List.finRange 16, subsetCard (sliceAt 4 S c) ≤ 8 := by
    intro c _
    apply Classical.byContradiction; intro hgt
    have := z4Pow4_heavy_card_le_124 hfree (c0 := c) (by omega)
    omega
  have hsum : sumN (fun c => subsetCard (sliceAt 4 S c)) (List.finRange 16) =
      sumN (fun _ => 8) (List.finRange 16) := by
    rw [← subsetCard_eq_sumN_slices, hcard, sumN_const, List.length_finRange]
  intro c
  exact sumN_eq_of_le_of_sum_eq _ _ (List.finRange 16) hall_le8 hsum c (List.mem_finRange c)

/-- **Master Three-Regime Phase Transition Theorem (`z4Pow_three_regime_phase_transition`)**:
    - **Regime I (`n ∈ {1, 2, 3}`, Super-Half-Density):**
      `α_4(Z_4^1) = 3 > 2`, `α_4(Z_4^2) = 10 > 8`, `α_4(Z_4^3) = 36 > 32`.
    - **Regime II (`n = 4`, Exact Critical Half-Density & Balanced Rigidity):**
      `α_4(Z_4^4) = 128 = 4^4 / 2`, any heavy fiber drops strictly to `≤ 124`, and EVERY
      extremal 128-element set has exact size `8` on all 16 fibers.
    - **Regime III (`∀ n ≥ 7`, Exponential Sub-Half-Density via Hadamard-Product Rank):**
      `α_4(Z_4^n) ≤ 2^(2n-1) - (2^(n-1) - n^2 - 1) < 4^n / 2` for ALL `n ≥ 7`. -/
theorem z4Pow_three_regime_phase_transition :
    (Z4.ExactMax 3 ∧ Z4xZ4.ExactMax 10 ∧ Z4xZ4xZ4.ExactMax 36) ∧
    ((Z4Pow 4).ExactMax 128 ∧
     (∀ S, (Z4Pow 4).AP4Free S → subsetCard S = 128 → ∀ c : Fin 16, subsetCard (sliceAt 4 S c) = 8)) ∧
    (∀ n : Nat, 7 ≤ n → ∀ S : Fin (2 ^ n * 2 ^ n) → Bool, (Z4Pow n).AP4Free S →
      subsetCard S + (2 ^ (n - 1) - n * n - 1) ≤ 2 ^ (2 * n - 1) ∧
      subsetCard S < 2 ^ (2 * n - 1)) :=
  ⟨⟨exact_Z4, exact_Z4xZ4, exact_Z4xZ4xZ4⟩,
   ⟨exact_Z4Pow4_128, fun _ hf hc => z4Pow4_extremal_balanced hf hc⟩,
   fun _ hn S hf => z4Pow_exponential_subhalf_ge_7 hn S hf⟩

end Z4Pow4ExactAndHadamard
