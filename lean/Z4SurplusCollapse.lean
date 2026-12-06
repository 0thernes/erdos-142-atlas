import Z4RankObstruction

/-!
# Exponential Surplus Collapse for 4-AP-Free Subsets of `(ℤ/4ℤ)^n`: `α_4((ℤ/4ℤ)^n) ≤ 2^{2n-1} + n + 1`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`) formalization upgrading the `-1` strict drop
of `Z4RankObstruction.lean` (`α_4(ℤ_4^n) ≤ 2^{2n-1} + 2^{n-1} - 1`) to an **exponential
`-Ω(2^n)` surplus collapse** for **every** dimension `n ≥ 2`:

## Main Theorem (`z4Pow_exponential_surplus_collapse`)
For **every** `n ≥ 2` and **every** 4-AP-free subset `S ⊆ (ℤ/4ℤ)^n`:
```
  subsetCard S ≤ 2 ^ (2 * n - 1) + n + 1.
```
- At `n = 3`: `2^5 + 3 + 1 = 36 = α_4((ℤ/4ℤ)^3)` (**exact equality**!).
- At `n = 4`: `α_4((ℤ/4ℤ)^4) ≤ 133` (strictly sharpening `136` from `Exponent4GroupBound`
  and `135` from `Z4RankObstruction`).
- At `n = 5`: `α_4((ℤ/4ℤ)^5) ≤ 518` (strictly sharpening `528` and `527` by `-9`).
- At `n = 10`: `α_4((ℤ/4ℤ)^{10}) ≤ 524,299` (collapsing `97.8%` of the `2^{n-1} = 512` surplus).

## Proof Architecture (Elementary Four-Coset Lemma + Over-Coverage Deletion + `F_2` Pigeonhole)
1. If no fiber `S_c` exceeds `2^{n-1}`, then `|S| ≤ 2^n * 2^{n-1} = 2^{2n-1}` immediately.
2. Otherwise left-translate so the heavy fiber is `c = 0` (`|S_0| > 2^{n-1}`). Then every
   nonzero fiber `c ≠ 0` avoids `c` and satisfies `|S_c| ≤ 2^{n-1}`. Partition `F_2^n \ {0}`
   into:
   - `W`: affine-hyperplane fibers (`|S_c| = 2^{n-1}` and `|avoidsDir(S_c)| = 2^{n-1}`),
   - `B`: non-hyperplane half-size fibers (`|S_c| = 2^{n-1}` and `|avoidsDir(S_c)| < 2^{n-1}`),
   - `D`: deficient fibers (`δ_c := 2^{n-1} - |S_c| ≥ 1`).
3. **Four-Coset Lemma (`non_hyperplane_avoids_le_quarter`)**: for every `c ∈ B`,
   `H = stabsDir(S_c)` and `c ⊕ H = avoidsDir(S_c)` leave an uncovered vector `v`, producing
   four pairwise disjoint cosets `H, c ⊕ H, v ⊕ H, (v ⊕ c) ⊕ H`, so `|avoidsDir(S_c)| ≤ 2^{n-2}`.
4. **Complement Degree Bound (`deg_le_half_plus_def`)**: for every `c ∈ D`,
   `deg(c) ≤ 2^{n-1} - 1 + δ_c`.
5. **Double-Counting Surplus Budget**: letting `E_0` be the number of unordered over-covered
   pairs `{c_1, c_2} ⊆ W` (where both `c_1` and `c_2` avoid `c_1 ⊕ c_2`) and
   `Δ = 2^{2n-1} + 2^{n-1} - |S| ≥ ∑_{c ∈ D} δ_c`:
   `E_0 + |B| * 2^{n-2} ≤ ∑_{c ∈ D} δ_c ≤ Δ`, and `|D| ≤ Δ`.
6. **Vertex-Deletion + `F_2`-Rank Skew-Tournament Bound**: deleting one endpoint from each of
   the `E_0` over-covered pairs yields an induced pure skew-tournament `U ⊆ W` of size
   `|U| ≥ |W| - E_0`, and `F_2`-pigeonhole forces `|U| ≤ 2n + 1`. Combining gives
   `2^n - 1 = |W| + |B| + |D| ≤ (2n + 1 + E_0) + |B| + |D| ≤ 2n + 1 + 2 Δ`,
   hence `2 Δ ≥ 2^n - 2 - 2n`, i.e., `|S| ≤ 2^{2n-1} + n + 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Z4SurplusCollapse

open Order64Abelian Exponent4GroupBound Z4RankObstruction

/-! ## Section 1. Local Bitwise, List, and Counting Helpers -/

private theorem bit_xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  revert a b c; decide

private theorem bit_xor_cancel_left' (a b c : Bool) (h : xor c a = xor c b) : a = b := by
  revert a b c h; decide

private theorem bit_xor_reassoc4' (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d; decide

private theorem xor_self_zero (a : Nat) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp

private theorem xor_assoc' (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]; exact bit_xor_assoc' _ _ _

private theorem xor_reassoc4' (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]; exact bit_xor_reassoc4' _ _ _ _

private theorem xor_cancel_left' {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun z => z.testBit i) h
  simp only [Nat.testBit_xor] at hi
  exact bit_xor_cancel_left' _ _ _ hi

private theorem xor_invol_left (a d : Nat) : d ^^^ (d ^^^ a) = a := by
  rw [← xor_assoc', xor_self_zero, Nat.zero_xor]

private theorem xor_invol_right (a d : Nat) : (a ^^^ d) ^^^ d = a := by
  rw [xor_assoc', xor_self_zero, Nat.xor_zero]

private theorem xor_eq_zero_iff' {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h; exact xor_cancel_left' (c := a) (by rw [xor_self_zero]; exact h.symm)
  · rintro rfl; exact xor_self_zero a

private theorem pow2_pos' (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem nodup_filter' {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h; simp only [List.filter_cons]
    cases p x
    · exact nodup_filter' p xs h.2
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter' p xs h.2⟩

private theorem nodup_map_inj' {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj' hinj xs h.2⟩
    intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact h.1 (hinj y x hyx ▸ hy)

private def sumN {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumN f xs

private theorem sumN_congr {α : Type} {f g : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → sumN f l = sumN g l
  | [], _ => rfl
  | a :: as, h => by
    simp only [sumN, h a List.mem_cons_self, sumN_congr as (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumN_le {α : Type} {f g : α → Nat} :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → sumN f l ≤ sumN g l
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [sumN]
    have h1 := h a List.mem_cons_self
    have h2 := sumN_le as (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumN_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumN (fun x => f x + g x) l = sumN f l + sumN g l
  | [] => rfl
  | a :: as => by simp only [sumN, sumN_add f g as]; omega

private theorem sumN_const {α : Type} (c : Nat) :
    ∀ l : List α, sumN (fun _ => c) l = l.length * c
  | [] => by simp [sumN]
  | _ :: xs => by simp only [sumN, sumN_const c xs, List.length_cons, Nat.succ_mul]; omega

private theorem sumN_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Nat) :
    sumN (fun x => sumN (fun y => F x y) l2) l1 = sumN (fun y => sumN (fun x => F x y) l1) l2 := by
  induction l1 with
  | nil =>
    have hz : ∀ ls : List β, sumN (fun _ => 0) ls = 0 := by
      intro ls; induction ls with | nil => rfl | cons _ xs ih => simp [sumN, ih]
    simpa [sumN] using (hz l2).symm
  | cons a as ih =>
    simp only [sumN, ih]
    exact (sumN_add (fun y => F a y) (fun y => sumN (fun x => F x y) as) l2).symm

private theorem sumN_filter_eq {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = sumN (fun x => if p x then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, sumN]
    cases p a <;> simp [ih] <;> omega

private theorem sumN_partition {α : Type} (f : α → Nat) (p : α → Bool) (l : List α) :
    sumN f l = sumN f (l.filter p) + sumN f (l.filter (fun x => !p x)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, sumN]
    cases p a <;> simp [sumN, ih] <;> omega

private def z4C' (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val / 2 ^ n
private def z4V' (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val % 2 ^ n

private theorem z4C'_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4C' n x < 2 ^ n :=
  Nat.div_lt_of_lt_mul x.isLt

private theorem z4V'_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4V' n x < 2 ^ n :=
  Nat.mod_lt _ (pow2_pos' n)

private def z4Pack' (n : Nat) (c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) : Fin (2 ^ n * 2 ^ n) :=
  ⟨c * 2 ^ n + v, by
    have hm : (c + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hm
    omega⟩

private theorem z4Pack'_ext {n c1 v1 c2 v2 : Nat} {hc1 : c1 < 2 ^ n} {hv1 : v1 < 2 ^ n}
    {hc2 : c2 < 2 ^ n} {hv2 : v2 < 2 ^ n} (hc : c1 = c2) (hv : v1 = v2) :
    z4Pack' n c1 v1 hc1 hv1 = z4Pack' n c2 v2 hc2 hv2 := by
  apply Fin.ext; dsimp only [z4Pack']; rw [hc, hv]

private theorem z4C'_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4C' n (z4Pack' n c v hc hv) = c := by
  dsimp only [z4C', z4Pack']
  rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos' n), Nat.div_eq_of_lt hv, Nat.add_zero]

private theorem z4V'_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4V' n (z4Pack' n c v hc hv) = v := by
  dsimp only [z4V', z4Pack']
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private theorem z4Pack'_eta (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) :
    z4Pack' n (z4C' n x) (z4V' n x) (z4C'_lt n x) (z4V'_lt n x) = x := by
  apply Fin.ext
  change x.val / 2 ^ n * 2 ^ n + x.val % 2 ^ n = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem z4Pow_mul_pack' (n c1 v1 c2 v2 : Nat)
    (hc1 : c1 < 2 ^ n) (hv1 : v1 < 2 ^ n) (hc2 : c2 < 2 ^ n) (hv2 : v2 < 2 ^ n) :
    (Z4Pow n).mul (z4Pack' n c1 v1 hc1 hv1) (z4Pack' n c2 v2 hc2 hv2) =
      z4Pack' n (c1 ^^^ c2) (v1 ^^^ v2 ^^^ (c1 &&& c2))
        (Nat.xor_lt_two_pow hc1 hc2)
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv1 hv2) (Nat.lt_of_le_of_lt Nat.and_le_left hc1)) := by
  apply Fin.ext
  change ((c1 * 2 ^ n + v1) / 2 ^ n ^^^ (c2 * 2 ^ n + v2) / 2 ^ n) * 2 ^ n +
         ((c1 * 2 ^ n + v1) % 2 ^ n ^^^ (c2 * 2 ^ n + v2) % 2 ^ n ^^^
          ((c1 * 2 ^ n + v1) / 2 ^ n &&& (c2 * 2 ^ n + v2) / 2 ^ n)) =
         (c1 ^^^ c2) * 2 ^ n + (v1 ^^^ v2 ^^^ (c1 &&& c2))
  have hd1 : (c1 * 2 ^ n + v1) / 2 ^ n = c1 := z4C'_pack n c1 v1 hc1 hv1
  have hd2 : (c2 * 2 ^ n + v2) / 2 ^ n = c2 := z4C'_pack n c2 v2 hc2 hv2
  have hm1 : (c1 * 2 ^ n + v1) % 2 ^ n = v1 := z4V'_pack n c1 v1 hc1 hv1
  have hm2 : (c2 * 2 ^ n + v2) % 2 ^ n = v2 := z4V'_pack n c2 v2 hc2 hv2
  rw [hd1, hd2, hm1, hm2]

private theorem subsetCard_eq_sumN_slices (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) :
    subsetCard S = sumN (fun c => subsetCard (sliceAt n S c)) (List.finRange (2 ^ n)) := by
  let pairs : List (Fin (2 ^ n * 2 ^ n)) :=
    (List.finRange (2 ^ n)).flatMap fun c =>
      (List.finRange (2 ^ n)).map fun v => z4Pack' n c.val v.val c.isLt v.isLt
  have hflat : ∀ cs : List (Fin (2 ^ n)),
      ((cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4Pack' n c.val v.val c.isLt v.isLt).filter S).length =
      sumN (fun c => subsetCard (sliceAt n S c)) cs := by
    intro cs; induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
        List.length_map, sumN, ih, subsetCard]; rfl
  rw [← hflat (List.finRange (2 ^ n))]
  have hnd : pairs.Nodup := by
    dsimp only [pairs]
    have haux : ∀ cs : List (Fin (2 ^ n)), cs.Nodup →
        (cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4Pack' n c.val v.val c.isLt v.isLt).Nodup := by
      intro cs; induction cs with
      | nil => intro _; exact List.nodup_nil
      | cons c rest ih =>
        intro hnd'; rw [List.nodup_cons] at hnd'
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj' (fun v1 v2 he => Fin.ext (by have := congrArg (z4V' n) he; simpa [z4V'_pack] using this)) _ (List.nodup_finRange _),
          ih hnd'.2, fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c2, hc2, hy2⟩ := List.mem_flatMap.mp hy
        obtain ⟨v2, _, heq⟩ := List.mem_map.mp hy2
        have hcEq : c = c2 := Fin.ext (by have := congrArg (z4C' n) heq; simpa [z4C'_pack] using this.symm)
        exact hnd'.1 (hcEq ▸ hc2)
    exact haux _ (List.nodup_finRange _)
  have hperm : pairs.Perm (List.finRange (2 ^ n * 2 ^ n)) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun x =>
      ⟨fun _ => List.mem_finRange x, fun _ => List.mem_flatMap.mpr
        ⟨⟨z4C' n x, z4C'_lt n x⟩, List.mem_finRange _, List.mem_map.mpr
          ⟨⟨z4V' n x, z4V'_lt n x⟩, List.mem_finRange _, z4Pack'_eta n x⟩⟩⟩
  exact (hperm.filter S).length_eq.symm

private theorem leftMul_pres {n : Nat} (e : Fin (2 ^ n * 2 ^ n))
    {S : Fin (2 ^ n * 2 ^ n) → Bool} (hfree : (Z4Pow n).AP4Free S) :
    (Z4Pow n).AP4Free (fun x => S ((Z4Pow n).mul e x)) ∧
    subsetCard (fun x => S ((Z4Pow n).mul e x)) = subsetCard S := by
  let G := Z4Pow n
  constructor
  · intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    have h1 : G.mul (G.mul e a) g = G.mul e (G.mul a g) := G.mul_assoc e a g
    have h2 : G.mul (G.mul (G.mul e a) g) g = G.mul e (G.mul (G.mul a g) g) := by rw [h1, G.mul_assoc]
    have h3 : G.mul (G.mul (G.mul (G.mul e a) g) g) g = G.mul e (G.mul (G.mul (G.mul a g) g) g) := by rw [h2, G.mul_assoc]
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
    rw [List.filter_map, List.length_map] at hlen; exact hlen

/-! ## Section 2. Four-Coset Stabilizer Bound & Complement Degree Bound -/

/-- **Four-Coset Lemma (`non_hyperplane_avoids_le_quarter`)**:
    If `A ⊆ F_2^n` (`n ≥ 2`) has size `2^(n-1)`, avoids `d0`, and is NOT an affine hyperplane
    (`|avoidsDir A| < 2^(n-1)`), then `H = stabsDir A` has four pairwise disjoint cosets
    `H, d0 ⊕ H, v ⊕ H, (v ⊕ d0) ⊕ H` in `F_2^n`, forcing `|avoidsDir A| ≤ 2^(n-2)`. -/
theorem non_hyperplane_avoids_le_quarter {n : Nat} (hn : 2 ≤ n) (A : Fin (2 ^ n) → Bool)
    (hcard : subsetCard A = 2 ^ (n - 1))
    (d0 : Fin (2 ^ n)) (hd0 : avoidsDir n A d0 = true)
    (hlt : subsetCard (avoidsDir n A) < 2 ^ (n - 1)) :
    subsetCard (avoidsDir n A) ≤ 2 ^ (n - 2) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow4 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ k => simp [Nat.pow_succ]; omega
  have hcard2 : 2 * subsetCard A = 2 ^ n := by rw [hcard, hpow]
  have hcomp : ∀ d, avoidsDir n A d = true →
      ∀ v : Fin (2 ^ n), A ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ = !(A v) :=
    fun d hd => avoidsDir_complement A hcard2 d hd
  have hcomp0 := hcomp d0 hd0
  -- Exact bijection `avoidsDir n A d = stabsDir n A (d ⊕ d0)`
  have hav_iff_stab : ∀ d : Fin (2 ^ n),
      avoidsDir n A d = stabsDir n A ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩ := by
    intro d
    cases hav : avoidsDir n A d
    · symm
      cases hs : stabsDir n A ⟨d.val ^^^ d0.val, Nat.xor_lt_two_pow d.isLt d0.isLt⟩
      · rfl
      · exfalso
        have hst : ∀ v : Fin (2 ^ n),
            A ⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ = A v :=
          fun v => beq_iff_eq.mp (List.all_eq_true.mp hs v (List.mem_finRange v))
        have havT : avoidsDir n A d = true := by
          unfold avoidsDir; rw [List.all_eq_true]; intro v _
          have h1 := hcomp0 ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
          have heq : (⟨(v.val ^^^ d.val) ^^^ d0.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt d.isLt) d0.isLt⟩ : Fin (2 ^ n)) =
                     ⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ :=
            Fin.ext (xor_assoc' v.val d.val d0.val)
          rw [heq, hst v] at h1; cases hAv : A v <;> simp_all
        rw [havT] at hav; cases hav
    · symm; unfold stabsDir; rw [List.all_eq_true]; intro v _; rw [beq_iff_eq]
      have h1 := hcomp d hav v
      have h2 := hcomp0 ⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩
      have heq : (⟨v.val ^^^ (d.val ^^^ d0.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow d.isLt d0.isLt)⟩ : Fin (2 ^ n)) =
                 ⟨(v.val ^^^ d.val) ^^^ d0.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt d.isLt) d0.isLt⟩ :=
        Fin.ext (xor_assoc' v.val d.val d0.val).symm
      rw [heq, h2, h1]; cases A v <;> rfl
  -- Subgroup closure of `H := stabsDir n A`
  let H := stabsDir n A
  have hH_xor : ∀ x y : Fin (2 ^ n), H x = true → H y = true →
      H ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ = true := by
    intro x y hx hy; unfold H stabsDir at hx hy ⊢
    rw [List.all_eq_true]; intro v _; rw [beq_iff_eq]
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp hx v (List.mem_finRange v))
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp hy ⟨v.val ^^^ x.val, Nat.xor_lt_two_pow v.isLt x.isLt⟩ (List.mem_finRange _))
    have heq : (⟨v.val ^^^ (x.val ^^^ y.val), Nat.xor_lt_two_pow v.isLt (Nat.xor_lt_two_pow x.isLt y.isLt)⟩ : Fin (2 ^ n)) =
               ⟨(v.val ^^^ x.val) ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v.isLt x.isLt) y.isLt⟩ :=
      Fin.ext (xor_assoc' v.val x.val y.val).symm
    rw [heq, h2, h1]
  have hd0_notH : H d0 = false := by
    cases h : H d0
    · rfl
    · exfalso
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp h ⟨0, pow2_pos' n⟩ (List.mem_finRange _))
      have h2 := hcomp0 ⟨0, pow2_pos' n⟩
      rw [h1] at h2; cases hAv : A ⟨0, pow2_pos' n⟩ <;> rw [hAv] at h2 <;> cases h2
  -- Bijection `|avoidsDir| = |H|`
  let sh (t : Fin (2 ^ n)) : Fin (2 ^ n) → Fin (2 ^ n) :=
    fun x => ⟨x.val ^^^ t.val, Nat.xor_lt_two_pow x.isLt t.isLt⟩
  have hsh_inv : ∀ t x, sh t (sh t x) = x := fun t x => Fin.ext (xor_invol_right x.val t.val)
  have hsh_inj : ∀ t x y, sh t x = sh t y → x = y := fun t x y h => by
    have := congrArg (sh t) h; rw [hsh_inv, hsh_inv] at this; exact this
  have hcardEq : subsetCard (avoidsDir n A) = subsetCard H := by
    have hperm : ((List.finRange (2 ^ n)).map (sh d0)).Perm (List.finRange (2 ^ n)) :=
      (List.perm_ext_iff_of_nodup (nodup_map_inj' (hsh_inj d0) _ (List.nodup_finRange _)) (List.nodup_finRange _)).mpr
        fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨sh d0 y, List.mem_finRange _, hsh_inv d0 y⟩⟩
    have hlen := (hperm.filter H).length_eq
    rw [List.filter_map, List.length_map] at hlen
    have hc : (List.finRange (2 ^ n)).filter (fun d => H (sh d0 d)) =
              (List.finRange (2 ^ n)).filter (avoidsDir n A) :=
      List.filter_congr (fun d _ => (hav_iff_stab d).symm)
    change ((List.finRange (2 ^ n)).filter (fun d => H (sh d0 d))).length = subsetCard H at hlen
    rw [hc] at hlen; exact hlen
  -- Since `|H| + |avoidsDir| = 2 * |H| < 2^n`, there exists `v` outside BOTH `H` and `avoidsDir`!
  have hexV : ∃ v : Fin (2 ^ n), H v = false ∧ avoidsDir n A v = false := by
    let rem := (List.finRange (2 ^ n)).filter (fun x => !H x && !avoidsDir n A x)
    cases hrem : rem with
    | cons v _ =>
      have hm : v ∈ rem := hrem ▸ List.mem_cons_self
      have hv := (List.mem_filter.mp hm).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
      exact ⟨v, hv.1, hv.2⟩
    | nil =>
      exfalso
      have hcov : ∀ x : Fin (2 ^ n), H x = true ∨ avoidsDir n A x = true := by
        intro x
        cases h1 : H x
        · cases h2 : avoidsDir n A x
          · exfalso
            have hm : x ∈ rem := List.mem_filter.mpr ⟨List.mem_finRange x, by simp [h1, h2]⟩
            rw [hrem] at hm; cases hm
          · exact Or.inr rfl
        · exact Or.inl rfl
      have hsum : (List.finRange (2 ^ n)).length ≤ subsetCard H + subsetCard (avoidsDir n A) := by
        have hgo : ∀ l : List (Fin (2 ^ n)), l.length ≤ (l.filter H).length + (l.filter (avoidsDir n A)).length := by
          intro l; induction l with
          | nil => simp
          | cons u us ih =>
            simp only [List.filter_cons, List.length_cons]
            rcases hcov u with h1 | h2
            · rw [h1]; cases avoidsDir n A u <;> simp <;> omega
            · rw [h2]; cases H u <;> simp <;> omega
        exact hgo (List.finRange (2 ^ n))
      rw [List.length_finRange, ← hcardEq] at hsum; omega
  obtain ⟨v, hv_notH, hv_notAv⟩ := hexV
  have hvd0_notH : H (sh d0 v) = false := by
    dsimp only [H, sh]; rw [← hav_iff_stab v]; exact hv_notAv
  -- Four pairwise disjoint cosets of `H` of size `|H|` each!
  let LH := (List.finRange (2 ^ n)).filter H
  let C0 := LH
  let C1 := LH.map (sh d0)
  let C2 := LH.map (sh v)
  let C3 := LH.map (sh (sh d0 v))
  have hLH_nd : LH.Nodup := nodup_filter' H _ (List.nodup_finRange _)
  have hmemH : ∀ x, x ∈ LH → H x = true := fun x hx => (List.mem_filter.mp hx).2
  -- Key coset disjointness helper: if `H (t1 ⊕ t2) = false`, then `(LH.map (sh t1))` and `(LH.map (sh t2))` are disjoint!
  have hcoset_disj : ∀ t1 t2 : Fin (2 ^ n), H ⟨t1.val ^^^ t2.val, Nat.xor_lt_two_pow t1.isLt t2.isLt⟩ = false →
      ∀ x ∈ LH.map (sh t1), ∀ y ∈ LH.map (sh t2), x ≠ y := by
    intro t1 t2 hnot x hx y hy hxy
    subst hxy
    obtain ⟨h1, hh1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h2, hh2, heq⟩ := List.mem_map.mp hy
    have hv : h2.val ^^^ t2.val = h1.val ^^^ t1.val := congrArg Fin.val heq
    have hxor_eq : t1.val ^^^ t2.val = h1.val ^^^ h2.val := by
      have step1 : (h2.val ^^^ t2.val) ^^^ (h2.val ^^^ t1.val) = (h1.val ^^^ t1.val) ^^^ (h2.val ^^^ t1.val) := by
        rw [hv]
      rw [xor_reassoc4' h2.val t2.val h2.val t1.val, xor_self_zero, Nat.zero_xor,
          xor_reassoc4' h1.val t1.val h2.val t1.val, xor_self_zero, Nat.xor_zero, Nat.xor_comm t2.val t1.val] at step1
      exact step1
    have hfin : (⟨t1.val ^^^ t2.val, Nat.xor_lt_two_pow t1.isLt t2.isLt⟩ : Fin (2 ^ n)) =
                ⟨h1.val ^^^ h2.val, Nat.xor_lt_two_pow h1.isLt h2.isLt⟩ := Fin.ext hxor_eq
    have htrue := hH_xor h1 h2 (hmemH h1 hh1) (hmemH h2 hh2)
    rw [← hfin, hnot] at htrue; cases htrue
  let z0 : Fin (2 ^ n) := ⟨0, pow2_pos' n⟩
  have hC0_eq : C0 = LH.map (sh z0) := by
    have : sh z0 = id := by funext x; apply Fin.ext; simp [sh, z0]
    rw [this, List.map_id]
  have h01 : H ⟨z0.val ^^^ d0.val, Nat.xor_lt_two_pow z0.isLt d0.isLt⟩ = false := by
    have : (⟨z0.val ^^^ d0.val, Nat.xor_lt_two_pow z0.isLt d0.isLt⟩ : Fin (2 ^ n)) = d0 := Fin.ext (Nat.zero_xor _)
    rw [this]; exact hd0_notH
  have h02 : H ⟨z0.val ^^^ v.val, Nat.xor_lt_two_pow z0.isLt v.isLt⟩ = false := by
    have : (⟨z0.val ^^^ v.val, Nat.xor_lt_two_pow z0.isLt v.isLt⟩ : Fin (2 ^ n)) = v := Fin.ext (Nat.zero_xor _)
    rw [this]; exact hv_notH
  have h03 : H ⟨z0.val ^^^ (sh d0 v).val, Nat.xor_lt_two_pow z0.isLt (sh d0 v).isLt⟩ = false := by
    have : (⟨z0.val ^^^ (sh d0 v).val, Nat.xor_lt_two_pow z0.isLt (sh d0 v).isLt⟩ : Fin (2 ^ n)) = sh d0 v :=
      Fin.ext (Nat.zero_xor _)
    rw [this]; exact hvd0_notH
  have h12 : H ⟨d0.val ^^^ v.val, Nat.xor_lt_two_pow d0.isLt v.isLt⟩ = false := by
    have : (⟨d0.val ^^^ v.val, Nat.xor_lt_two_pow d0.isLt v.isLt⟩ : Fin (2 ^ n)) = sh d0 v :=
      Fin.ext (Nat.xor_comm d0.val v.val)
    rw [this]; exact hvd0_notH
  have h13 : H ⟨d0.val ^^^ (sh d0 v).val, Nat.xor_lt_two_pow d0.isLt (sh d0 v).isLt⟩ = false := by
    have : (⟨d0.val ^^^ (sh d0 v).val, Nat.xor_lt_two_pow d0.isLt (sh d0 v).isLt⟩ : Fin (2 ^ n)) = v :=
      Fin.ext (by dsimp [sh]; rw [Nat.xor_comm v.val d0.val, xor_invol_left])
    rw [this]; exact hv_notH
  have h23 : H ⟨v.val ^^^ (sh d0 v).val, Nat.xor_lt_two_pow v.isLt (sh d0 v).isLt⟩ = false := by
    have : (⟨v.val ^^^ (sh d0 v).val, Nat.xor_lt_two_pow v.isLt (sh d0 v).isLt⟩ : Fin (2 ^ n)) = d0 :=
      Fin.ext (by dsimp [sh]; exact xor_invol_left d0.val v.val)
    rw [this]; exact hd0_notH
  have hnd_all : (C0 ++ C1 ++ C2 ++ C3).Nodup := by
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hLH_nd, nodup_map_inj' (hsh_inj d0) LH hLH_nd, fun x hx y hy => by
        rw [hC0_eq] at hx; exact hcoset_disj z0 d0 h01 x hx y hy⟩,
      nodup_map_inj' (hsh_inj v) LH hLH_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with h0 | h1
        · rw [hC0_eq] at h0; exact hcoset_disj z0 v h02 x h0 y hy
        · exact hcoset_disj d0 v h12 x h1 y hy⟩,
      nodup_map_inj' (hsh_inj (sh d0 v)) LH hLH_nd, fun x hx y hy => by
        rcases List.mem_append.mp hx with h01' | h2
        · rcases List.mem_append.mp h01' with h0 | h1
          · rw [hC0_eq] at h0; exact hcoset_disj z0 (sh d0 v) h03 x h0 y hy
          · exact hcoset_disj d0 (sh d0 v) h13 x h1 y hy
        · exact hcoset_disj v (sh d0 v) h23 x h2 y hy⟩
  have hle := hnd_all.length_le_of_subset (l₂ := List.finRange (2 ^ n)) (fun _ _ => List.mem_finRange _)
  simp only [List.length_append, List.length_map, List.length_finRange, C0, C1, C2, C3] at hle
  change subsetCard H + subsetCard H + subsetCard H + subsetCard H ≤ 2 ^ n at hle
  rw [← hcardEq] at hle
  omega

/-- Complement bound: for any nonempty `A ⊆ F_2^n`, `|A| + |avoidsDir A| ≤ 2^n`. -/
theorem card_add_avoids_le {n : Nat} (A : Fin (2 ^ n) → Bool) (hne : 0 < subsetCard A) :
    subsetCard A + subsetCard (avoidsDir n A) ≤ 2 ^ n := by
  cases hfilt : (List.finRange (2 ^ n)).filter A with
  | nil => unfold subsetCard at hne; rw [hfilt] at hne; simp at hne
  | cons x0 _ =>
    have hm : x0 ∈ (List.finRange (2 ^ n)).filter A := hfilt ▸ List.mem_cons_self
    have hx0 : A x0 = true := (List.mem_filter.mp hm).2
    let sh : Fin (2 ^ n) → Fin (2 ^ n) := fun x => ⟨x0.val ^^^ x.val, Nat.xor_lt_two_pow x0.isLt x.isLt⟩
    have hsh_inj : ∀ a b, sh a = sh b → a = b := fun _ _ h => Fin.ext (xor_cancel_left' (congrArg Fin.val h))
    let LA := ((List.finRange (2 ^ n)).filter A).map sh
    let LAv := (List.finRange (2 ^ n)).filter (avoidsDir n A)
    have hdisj : ∀ x ∈ LA, ∀ y ∈ LAv, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hAu : A u = true := (List.mem_filter.mp hu).2
      have hAv : avoidsDir n A (sh u) = true := (List.mem_filter.mp hy).2
      have hall := List.all_eq_true.mp hAv x0 (List.mem_finRange x0)
      have heq : (⟨x0.val ^^^ (sh u).val, Nat.xor_lt_two_pow x0.isLt (sh u).isLt⟩ : Fin (2 ^ n)) = u :=
        Fin.ext (xor_invol_left u.val x0.val)
      rw [heq, hx0, hAu] at hall; simp at hall
    have hnd : (LA ++ LAv).Nodup :=
      List.nodup_append.mpr ⟨nodup_map_inj' hsh_inj _ (nodup_filter' A _ (List.nodup_finRange _)),
        nodup_filter' _ _ (List.nodup_finRange _), hdisj⟩
    have hle := hnd.length_le_of_subset (l₂ := List.finRange (2 ^ n)) (fun _ _ => List.mem_finRange _)
    simp only [List.length_append, List.length_map, List.length_finRange, LA, LAv] at hle
    exact hle

/-! ## Section 3. General `F_2`-Rank Skew-Tournament Bound (`|U| ≤ 2n + 1`) & Edge Deletion -/

private def xorSumList {α : Type} (val : α → Nat) : List α → Nat → Nat
  | [], _ => 0
  | u :: us, M => (if M % 2 = 1 then val u else 0) ^^^ xorSumList val us (M / 2)

private def popParList : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, M => xor (decide (M % 2 = 1)) (popParList k (M / 2))

private theorem xorSumList_lt {α : Type} (n : Nat) (val : α → Nat) :
    ∀ (L : List α) (M : Nat), (∀ u ∈ L, val u < 2 ^ n) → xorSumList val L M < 2 ^ n
  | [], _, _ => pow2_pos' n
  | u :: us, M, hval => by
    simp only [xorSumList]
    have h1 : (if M % 2 = 1 then val u else 0) < 2 ^ n := by
      split
      · exact hval u List.mem_cons_self
      · exact pow2_pos' n
    exact Nat.xor_lt_two_pow h1 (xorSumList_lt n val us (M / 2) (fun x hx => hval x (List.mem_cons_of_mem u hx)))

private theorem xorSumList_xor {α : Type} (val : α → Nat) :
    ∀ (L : List α) (M1 M2 : Nat),
      xorSumList val L (M1 ^^^ M2) = xorSumList val L M1 ^^^ xorSumList val L M2
  | [], _, _ => by simp [xorSumList]
  | u :: us, M1, M2 => by
    simp only [xorSumList]
    have hdiv : (M1 ^^^ M2) / 2 = (M1 / 2) ^^^ (M2 / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor, Nat.testBit_div_two]
    have hmod : ((M1 ^^^ M2) % 2 == 1) = xor (M1 % 2 == 1) (M2 % 2 == 1) := by
      have h0 := Nat.testBit_xor M1 M2 0
      simp only [Nat.testBit_zero] at h0
      exact h0
    rw [hdiv, xorSumList_xor val us (M1 / 2) (M2 / 2), xor_reassoc4']
    congr 1
    have h12 : ∀ k : Nat, (k % 2 == 1) = true ↔ k % 2 = 1 := fun k => beq_iff_eq
    have h12f : ∀ k : Nat, (k % 2 == 1) = false ↔ k % 2 ≠ 1 := fun k => beq_eq_false_iff_ne
    cases b1 : (M1 % 2 == 1) <;> cases b2 : (M2 % 2 == 1)
    · rw [b1, b2] at hmod
      have a1 := (h12f M1).mp b1; have a2 := (h12f M2).mp b2; have a3 := (h12f (M1 ^^^ M2)).mp hmod
      simp [a1, a2, a3]
    · rw [b1, b2] at hmod
      have a1 := (h12f M1).mp b1; have a2 := (h12 M2).mp b2; have a3 := (h12 (M1 ^^^ M2)).mp hmod
      simp [a1, a2, a3]
    · rw [b1, b2] at hmod
      have a1 := (h12 M1).mp b1; have a2 := (h12f M2).mp b2; have a3 := (h12 (M1 ^^^ M2)).mp hmod
      simp [a1, a2, a3]
    · rw [b1, b2] at hmod
      have a1 := (h12 M1).mp b1; have a2 := (h12 M2).mp b2; have a3 := (h12f (M1 ^^^ M2)).mp hmod
      simp [a1, a2, a3]

-- Clean recursive skew-form evaluation on a list `L`!
private theorem skew_eval_disjoint {n : Nat} (a : Fin (2 ^ n) → Nat) (w : Fin (2 ^ n)) :
    ∀ (L : List (Fin (2 ^ n))) (M : Nat),
      (∀ u ∈ L, xor (parityDot n (a u) w.val) (parityDot n (a w) u.val) = true) →
      xor (parityDot n (xorSumList a L M) w.val) (parityDot n (a w) (xorSumList (fun x => x.val) L M)) =
      popParList L.length M
  | [], M, _ => by simp [xorSumList, popParList, parityDot_zero_left, parityDot_zero_right]
  | u :: us, M, hall => by
    simp only [xorSumList, List.length_cons, popParList, parityDot_xor_left, parityDot_xor_right]
    rw [bit_xor_reassoc4', skew_eval_disjoint a w us (M / 2) (fun x hx => hall x (List.mem_cons_of_mem u hx))]
    congr 1
    by_cases hm : M % 2 = 1
    · simp [hm, hall u List.mem_cons_self]
    · simp [hm, parityDot_zero_left, parityDot_zero_right]

private theorem skew_eval_active_mem {n : Nat} (a : Fin (2 ^ n) → Nat) :
    ∀ (L : List (Fin (2 ^ n))) (M : Nat),
      L.Nodup →
      (∀ u ∈ L, ∀ v ∈ L, u ≠ v → xor (parityDot n (a u) v.val) (parityDot n (a v) u.val) = true) →
      M < 2 ^ L.length → M ≠ 0 →
      ∃ w ∈ L,
        xor (parityDot n (xorSumList a L M) w.val) (parityDot n (a w) (xorSumList (fun x => x.val) L M)) =
        !(popParList L.length M) := by
  intro L
  induction L with
  | nil => intro M _ _ hlt hne; simp at hlt; omega
  | cons u us ih =>
    intro M hnd htourn hlt hne
    rw [List.nodup_cons] at hnd
    by_cases hm : M % 2 = 1
    · -- `u` itself is active!
      refine ⟨u, List.mem_cons_self, ?_⟩
      simp only [xorSumList, hm, ↓reduceIte, List.length_cons, popParList, decide_true,
        parityDot_xor_left, parityDot_xor_right]
      rw [bit_xor_reassoc4', Bool.xor_self, Bool.false_xor]
      rw [skew_eval_disjoint a u us (M / 2) (fun x hx =>
        htourn x (List.mem_cons_of_mem u hx) u List.mem_cons_self (fun heq => hnd.1 (heq ▸ hx)))]
      cases popParList us.length (M / 2) <;> rfl
    · -- `M` is even, so `M / 2 ≠ 0` and `M / 2 < 2 ^ us.length`!
      have hdiv_ne : M / 2 ≠ 0 := by omega
      have hdiv_lt : M / 2 < 2 ^ us.length := by
        simp only [List.length_cons, Nat.pow_succ] at hlt; omega
      obtain ⟨w, hw, hweval⟩ := ih (M / 2) hnd.2
        (fun x hx y hy hxy => htourn x (List.mem_cons_of_mem u hx) y (List.mem_cons_of_mem u hy) hxy)
        hdiv_lt hdiv_ne
      refine ⟨w, List.mem_cons_of_mem u hw, ?_⟩
      simp only [xorSumList, hm, ↓reduceIte, List.length_cons, popParList, decide_false,
        Bool.false_xor, Nat.zero_xor]
      exact hweval

/-- **General `F_2`-Rank Skew-Tournament Bound (`skew_tournament_card_le`)**:
    Any `Nodup` subset `U ⊆ F_2^n` with vectors `a : Fin (2^n) → Nat` (`a u < 2^n`) forming a
    pure skew-symmetric tournament (`⟨a_u, v⟩ ⊕ ⟨a_v, u⟩ = 1` for all `u ≠ v` in `U`)
    has cardinality **`|U| ≤ 2 * n + 1`**! -/
theorem skew_tournament_card_le {n : Nat} (U : List (Fin (2 ^ n))) (hnd : U.Nodup)
    (a : Fin (2 ^ n) → Nat) (ha_lt : ∀ u ∈ U, a u < 2 ^ n)
    (htourn : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      xor (parityDot n (a u) v.val) (parityDot n (a v) u.val) = true) :
    U.length ≤ 2 * n + 1 := by
  by_cases hle : U.length ≤ 2 * n + 1
  · exact hle
  · exfalso
    cases U with
    | nil => simp at hle
    | cons u0 rest =>
      rw [List.nodup_cons] at hnd
      have hL_gt : 2 * n < rest.length := by simp at hle; omega
      have hpow_lt : 2 ^ (2 * n) < 2 ^ rest.length := Nat.pow_lt_pow_right (by decide) hL_gt
      have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]
      let T : Fin (2 ^ rest.length) → Fin (2 ^ (2 * n)) := fun M =>
        ⟨xorSumList (fun x => x.val) rest M.val + 2 ^ n * xorSumList a rest M.val, by
          rw [h2n]
          have h1 := xorSumList_lt n (fun x => x.val) rest M.val (fun x _ => x.isLt)
          have h2 := xorSumList_lt n a rest M.val (fun x hx => ha_lt x (List.mem_cons_of_mem u0 hx))
          have h3 : (xorSumList a rest M.val + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n :=
            Nat.mul_le_mul_right (2 ^ n) h2
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (xorSumList a rest M.val)] at h3; omega⟩
      obtain ⟨M1, M2, hne12, heqT⟩ := finite_pigeonhole hpow_lt T
      have hvalEq : xorSumList (fun x => x.val) rest M1.val + 2 ^ n * xorSumList a rest M1.val =
                    xorSumList (fun x => x.val) rest M2.val + 2 ^ n * xorSumList a rest M2.val :=
        congrArg Fin.val heqT
      have h1a := xorSumList_lt n (fun x => x.val) rest M1.val (fun x _ => x.isLt)
      have h1b := xorSumList_lt n (fun x => x.val) rest M2.val (fun x _ => x.isLt)
      have hCeq : xorSumList (fun x => x.val) rest M1.val = xorSumList (fun x => x.val) rest M2.val := by
        have hm1 := congrArg (· % 2 ^ n) hvalEq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at hm1
        exact hm1
      have hAeq : xorSumList a rest M1.val = xorSumList a rest M2.val := by
        have hmul : 2 ^ n * xorSumList a rest M1.val = 2 ^ n * xorSumList a rest M2.val := by omega
        exact Nat.eq_of_mul_eq_mul_left (pow2_pos' n) hmul
      let M := M1.val ^^^ M2.val
      have hM_lt : M < 2 ^ rest.length := Nat.xor_lt_two_pow M1.isLt M2.isLt
      have hM_ne : M ≠ 0 := fun hz => hne12 (Fin.ext (xor_eq_zero_iff'.mp hz))
      have hC0 : xorSumList (fun x => x.val) rest M = 0 := by
        dsimp only [M]; rw [xorSumList_xor, hCeq, xor_self_zero]
      have hA0 : xorSumList a rest M = 0 := by
        dsimp only [M]; rw [xorSumList_xor, hAeq, xor_self_zero]
      -- Evaluating against `u0 ∉ rest` gives `popParList rest.length M = false`
      have hparF : popParList rest.length M = false := by
        have h := skew_eval_disjoint a u0 rest M (fun x hx =>
          htourn x (List.mem_cons_of_mem u0 hx) u0 List.mem_cons_self (fun heq => hnd.1 (heq ▸ hx)))
        rw [hA0, hC0, parityDot_zero_left, parityDot_zero_right] at h
        exact h.symm
      -- Evaluating against some active `w ∈ rest` gives `!(popParList rest.length M) = false`!
      obtain ⟨w, _, hparT⟩ := skew_eval_active_mem a rest M hnd.2
        (fun x hx y hy hxy => htourn x (List.mem_cons_of_mem u0 hx) y (List.mem_cons_of_mem u0 hy) hxy)
        hM_lt hM_ne
      rw [hA0, hC0, parityDot_zero_left, parityDot_zero_right, hparF] at hparT
      cases hparT

/-- **Vertex-Deletion Independent Set Lemma (`independent_subset_of_edges`)**:
    Given a `Nodup` list `W` and a symmetric irreflexive edge predicate `over`, there exists a
    `Nodup` independent subset `U ⊆ W` (`∀ u v ∈ U, over u v = false`) satisfying
    `2 * W.length ≤ 2 * U.length + ∑_{u ∈ W} |{v ∈ W : over u v}|`. -/
theorem independent_subset_of_edges {α : Type} [DecidableEq α] (over : α → α → Bool)
    (hsymm : ∀ x y, over x y = over y x) (hirr : ∀ x, over x x = false) :
    ∀ (W : List α), W.Nodup →
      ∃ U : List α, U.Nodup ∧ (∀ u ∈ U, u ∈ W) ∧ (∀ u ∈ U, ∀ v ∈ U, over u v = false) ∧
        2 * W.length ≤ 2 * U.length + sumN (fun u => (W.filter (fun v => over u v)).length) W := by
  intro W
  have hstrong : ∀ k : Nat, ∀ W : List α, W.length ≤ k → W.Nodup →
      ∃ U : List α, U.Nodup ∧ (∀ u ∈ U, u ∈ W) ∧ (∀ u ∈ U, ∀ v ∈ U, over u v = false) ∧
        2 * W.length ≤ 2 * U.length + sumN (fun u => (W.filter (fun v => over u v)).length) W := by
    intro k; induction k with
    | zero =>
      intro W hlen _
      cases W with
      | nil => exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), by simp [sumN]⟩
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro W hlen hnd
      by_cases hall : ∀ u ∈ W, ∀ v ∈ W, over u v = false
      · exact ⟨W, hnd, fun _ h => h, hall, by omega⟩
      · -- Find an edge `(u0, v0)` in `W` cleanly via `List.find?` (zero `Classical.choice`!)
        have hex : ∃ u0 ∈ W, ∃ v0 ∈ W, over u0 v0 = true := by
          cases hf : W.filter (fun u => W.any (fun v => over u v)) with
          | cons u0 _ =>
            have hm : u0 ∈ W.filter (fun u => W.any (fun v => over u v)) := hf ▸ List.mem_cons_self
            have hu := List.mem_filter.mp hm
            obtain ⟨v0, hv0, hov⟩ := List.any_eq_true.mp hu.2
            exact ⟨u0, hu.1, v0, hv0, hov⟩
          | nil =>
            exfalso; apply hall; intro u hu v hv
            cases h : over u v
            · rfl
            · exfalso
              have hm : u ∈ W.filter (fun u => W.any (fun v => over u v)) :=
                List.mem_filter.mpr ⟨hu, List.any_eq_true.mpr ⟨v, hv, h⟩⟩
              rw [hf] at hm; cases hm
        obtain ⟨u0, hu0, v0, hv0, hov⟩ := hex
        let W' := W.filter (fun x => decide (x ≠ u0))
        have hW'_nd : W'.Nodup := nodup_filter' _ W hnd
        have hW'_sub : ∀ x ∈ W', x ∈ W := fun x hx => (List.mem_filter.mp hx).1
        have hW'_len : W'.length + 1 = W.length := by
          have haux : ∀ l : List α, l.Nodup → u0 ∈ l → (l.filter (fun x => decide (x ≠ u0))).length + 1 = l.length := by
            intro l; induction l with
            | nil => intro _ hm; cases hm
            | cons a as ihl =>
              intro hnd' hm; rw [List.nodup_cons] at hnd'; simp only [List.filter_cons, List.length_cons]
              cases List.mem_cons.mp hm with
              | inl heq =>
                rw [heq]
                have hkeep : as.filter (fun x => decide (x ≠ a)) = as :=
                  List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun h => hnd'.1 (h ▸ hx)))
                rw [hkeep]; simp
              | inr hmem =>
                have hne : a ≠ u0 := fun h => hnd'.1 (h ▸ hmem)
                have hrec := ihl hnd'.2 hmem; simp [hne]; omega
          exact haux W hnd hu0
        -- Show removing `u0` decreases the directed edge sum by at least `2`!
        have hdeg_drop : sumN (fun u => (W'.filter (fun v => over u v)).length) W' + 2 ≤
            sumN (fun u => (W.filter (fun v => over u v)).length) W := by
          have hsplitW := sumN_partition (fun u => (W.filter (fun v => over u v)).length)
            (fun x => decide (x ≠ u0)) W
          have hself : W.filter (fun x => !decide (x ≠ u0)) = [u0] := by
            have haux : ∀ l : List α, l.Nodup → u0 ∈ l → l.filter (fun x => !decide (x ≠ u0)) = [u0] := by
              intro l; induction l with
              | nil => intro _ hm; cases hm
              | cons a as ihl =>
                intro hnd' hm; rw [List.nodup_cons] at hnd'; simp only [List.filter_cons]
                cases List.mem_cons.mp hm with
                | inl heq =>
                  rw [heq]
                  have hnil : as.filter (fun x => !decide (x ≠ a)) = [] :=
                    List.filter_eq_nil_iff.mpr (fun x hx => by simp [show x ≠ a from fun h => hnd'.1 (h ▸ hx)])
                  have hda : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
                  rw [hda, hnil]; rfl
                | inr hmem =>
                  have hne : a ≠ u0 := fun h => hnd'.1 (h ▸ hmem)
                  have hda : decide (a ≠ u0) = true := decide_eq_true hne
                  rw [hda]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ihl hnd'.2 hmem
            exact haux W hnd hu0
          rw [hself] at hsplitW
          have hu0_deg : 1 ≤ (W.filter (fun v => over u0 v)).length := by
            have hm : v0 ∈ W.filter (fun v => over u0 v) := List.mem_filter.mpr ⟨hv0, hov⟩
            cases hf : W.filter (fun v => over u0 v) with
            | nil => rw [hf] at hm; cases hm
            | cons _ _ => simp
          have hv0_ne : v0 ≠ u0 := fun h => by rw [h, hirr] at hov; cases hov
          have hv0_in : v0 ∈ W' := List.mem_filter.mpr ⟨hv0, decide_eq_true hv0_ne⟩
          -- For every `u ∈ W'`, `(W'.filter (over u)).length + (if over u u0 then 1 else 0) = (W.filter (over u)).length`
          have hrow_diff : ∀ u ∈ W',
              (W'.filter (fun v => over u v)).length + (if over u u0 then 1 else 0) =
              (W.filter (fun v => over u v)).length := by
            intro u _
            have haux : ∀ l : List α, l.Nodup → u0 ∈ l →
                ((l.filter (fun x => decide (x ≠ u0))).filter (fun v => over u v)).length +
                (if over u u0 then 1 else 0) = (l.filter (fun v => over u v)).length := by
              intro l; induction l with
              | nil => intro _ hm; cases hm
              | cons a as ihl =>
                intro hnd' hm; rw [List.nodup_cons] at hnd'
                cases List.mem_cons.mp hm with
                | inl heq =>
                  rw [heq]
                  have hkeep : as.filter (fun x => decide (x ≠ a)) = as :=
                    List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun h => hnd'.1 (h ▸ hx)))
                  have hda : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
                  simp only [List.filter_cons, hda, Bool.false_eq_true, ↓reduceIte, hkeep]
                  cases over u a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
                | inr hmem =>
                  have hne : a ≠ u0 := fun h => hnd'.1 (h ▸ hmem)
                  have hrec := ihl hnd'.2 hmem
                  have hda : decide (a ≠ u0) = true := decide_eq_true hne
                  simp only [List.filter_cons, hda, ↓reduceIte]
                  cases over u a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
            exact haux W hnd hu0
          have hsum_rows : sumN (fun u => (W'.filter (fun v => over u v)).length) W' +
              sumN (fun u => if over u u0 then 1 else 0) W' =
              sumN (fun u => (W.filter (fun v => over u v)).length) W' := by
            rw [← sumN_add]; exact sumN_congr W' hrow_diff
          have hv0_contrib : 1 ≤ sumN (fun u => if over u u0 then 1 else 0) W' := by
            rw [← sumN_filter_eq]
            have hm : v0 ∈ W'.filter (fun u => over u u0) :=
              List.mem_filter.mpr ⟨hv0_in, by rw [hsymm]; exact hov⟩
            cases hf : W'.filter (fun u => over u u0) with
            | nil => rw [hf] at hm; cases hm
            | cons _ _ => simp
          change sumN (fun u => (W.filter (fun v => over u v)).length) W =
              sumN (fun u => (W.filter (fun v => over u v)).length) W' +
              ((W.filter (fun v => over u0 v)).length + 0) at hsplitW
          omega
        obtain ⟨U, hU_nd, hU_sub, hU_ind, hU_card⟩ := ih W' (by omega) hW'_nd
        exact ⟨U, hU_nd, fun u hu => hW'_sub u (hU_sub u hu), hU_ind, by omega⟩
  exact hstrong W.length W (Nat.le_refl _)

/-! ## Section 4. Master Exponential Surplus Collapse Theorem (`∀ n ≥ 2`) -/

/-- **MAIN THEOREM (`z4Pow_exponential_surplus_collapse`)**:
    For **every** `n ≥ 2` and **every** 4-AP-free subset `S ⊆ (ℤ/4ℤ)^n`:
    `subsetCard S ≤ 2 ^ (2 * n - 1) + n + 1`. -/
theorem z4Pow_exponential_surplus_collapse {n : Nat} (hn : 2 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    subsetCard S ≤ 2 ^ (2 * n - 1) + n + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (2 * n - 1) = 2 ^ n * 2 ^ (n - 1) := by
    have he : 2 * n - 1 = n + (n - 1) := by omega
    rw [he, Nat.pow_add]
  -- Case 1: No fiber exceeds `2^(n-1)` → `|S| ≤ 2^n * 2^(n-1) = 2^(2n-1)` immediately!
  cases hheavy : (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) with
  | nil =>
    have hall : ∀ c ∈ List.finRange (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
      intro c hc
      by_cases hgt : 2 ^ (n - 1) < subsetCard (sliceAt n S c)
      · have hm : c ∈ (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) :=
          List.mem_filter.mpr ⟨hc, decide_eq_true hgt⟩
        rw [hheavy] at hm; cases hm
      · omega
    have hsum := sumN_le (List.finRange (2 ^ n)) hall
    rw [← subsetCard_eq_sumN_slices, sumN_const, List.length_finRange, ← hpow2] at hsum
    omega
  | cons c0 _ =>
    -- Case 2: Heavy fiber `c0` exists; translate so `c = 0` is heavy!
    have hm0 : c0 ∈ (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) :=
      hheavy ▸ List.mem_cons_self
    have hc0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n S c0) :=
      of_decide_eq_true (List.mem_filter.mp hm0).2
    let e0 := z4Pack' n c0.val 0 c0.isLt (pow2_pos' n)
    let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
    have ⟨hTfree, hTcardEq⟩ := leftMul_pres e0 hfree
    rw [← hTcardEq]
    have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) := by
      have hsame : sliceAt n T ⟨0, pow2_pos' n⟩ = sliceAt n S c0 := by
        funext v; dsimp only [sliceAt, T, e0]
        change S ((Z4Pow n).mul (z4Pack' n c0.val 0 c0.isLt (pow2_pos' n)) (z4Pack' n 0 v.val (pow2_pos' n) v.isLt)) =
               S (z4Pack' n c0.val v.val c0.isLt v.isLt)
        rw [z4Pow_mul_pack']; congr 1
        apply z4Pack'_ext
        · exact Nat.xor_zero _
        · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
      rw [hsame]; exact hc0_heavy
    have hT0_no_avoid : ∀ d : Fin (2 ^ n), d.val ≠ 0 → avoidsDir n (sliceAt n T ⟨0, pow2_pos' n⟩) d = false := by
      intro d _
      cases hav : avoidsDir n (sliceAt n T ⟨0, pow2_pos' n⟩) d
      · rfl
      · exfalso; have hb := card_le_half_of_avoids (sliceAt n T ⟨0, pow2_pos' n⟩) d hav; omega
    have hTc_avoids_c : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
      intro c hc0
      have hne0 : (⟨0, pow2_pos' n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
      have hcross := ap4Free_avoids_cross hTfree hne0
      have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos' n) c.isLt⟩ : Fin (2 ^ n)) = c :=
        Fin.ext (Nat.zero_xor _)
      rw [hd_eq] at hcross
      rcases hcross with h0 | hc
      · rw [hT0_no_avoid c hc0] at h0; cases h0
      · exact hc
    have hTc_le_half : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
      intro c hc0
      have hb := card_le_half_of_avoids (sliceAt n T c) c (hTc_avoids_c c hc0); omega
    -- Nonzero fibers `nz` (`|nz| = 2^n - 1`) and deficit `δ c = 2^(n-1) - |T_c|`
    let nz : List (Fin (2 ^ n)) := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
    have hnz_mem : ∀ c : Fin (2 ^ n), c ∈ nz ↔ c.val ≠ 0 := fun c => by simp [nz]
    have hnz_nd : nz.Nodup := nodup_filter' _ _ (List.nodup_finRange _)
    have hnz_len : nz.length = 2 ^ n - 1 := by
      have hp := sumN_partition (fun _ => 1) (fun c : Fin (2 ^ n) => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
      rw [sumN_const, sumN_const, sumN_const, Nat.mul_one, Nat.mul_one, Nat.mul_one, List.length_finRange] at hp
      have hz1 : ((List.finRange (2 ^ n)).filter (fun c : Fin (2 ^ n) => !decide (c.val ≠ 0))).length = 1 := by
        have hperm : ((List.finRange (2 ^ n)).filter (fun c : Fin (2 ^ n) => !decide (c.val ≠ 0))).Perm [⟨0, pow2_pos' n⟩] :=
          (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _)) (by simp)).mpr fun x => by
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
              decide_eq_false_iff_not, Classical.not_not, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        exact hperm.length_eq
      change 2 ^ n = nz.length + _ at hp; omega
    -- Relate `|T|` to `Δ_nz := sumN (fun c => 2^(n-1) - |T_c|) nz`!
    let δ : Fin (2 ^ n) → Nat := fun c => 2 ^ (n - 1) - subsetCard (sliceAt n T c)
    let Δ_nz : Nat := sumN δ nz
    have hT_card_bound : subsetCard T + Δ_nz ≤ 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
      have hsplit0 := sumN_partition (fun c => subsetCard (sliceAt n T c))
        (fun c : Fin (2 ^ n) => decide (c.val ≠ 0)) (List.finRange (2 ^ n))
      rw [← subsetCard_eq_sumN_slices] at hsplit0
      have hzero_list : (List.finRange (2 ^ n)).filter (fun c : Fin (2 ^ n) => !decide (c.val ≠ 0)) = [⟨0, pow2_pos' n⟩] := by
        have hperm : ((List.finRange (2 ^ n)).filter (fun c : Fin (2 ^ n) => !decide (c.val ≠ 0))).Perm [⟨0, pow2_pos' n⟩] :=
          (List.perm_ext_iff_of_nodup (nodup_filter' _ _ (List.nodup_finRange _)) (by simp)).mpr fun x => by
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
              decide_eq_false_iff_not, Classical.not_not, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        exact List.perm_singleton.mp hperm
      rw [hzero_list] at hsplit0
      have hT0_le : subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) ≤ 2 ^ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hnz_sum : sumN (fun c => subsetCard (sliceAt n T c)) nz + Δ_nz = (2 ^ n - 1) * 2 ^ (n - 1) := by
        dsimp only [Δ_nz]
        rw [← sumN_add]
        have hc : ∀ c ∈ nz, subsetCard (sliceAt n T c) + δ c = 2 ^ (n - 1) := by
          intro c hc; have := hTc_le_half c ((hnz_mem c).mp hc); dsimp only [δ]; omega
        rw [sumN_congr nz hc, sumN_const, hnz_len]
      change subsetCard T = sumN (fun c => subsetCard (sliceAt n T c)) nz +
        (subsetCard (sliceAt n T ⟨0, pow2_pos' n⟩) + 0) at hsplit0
      have hmul_id : (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ n = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
        have h1 : (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n * 2 ^ (n - 1) := by
          have hpos := pow2_pos' n
          have : (2 ^ n - 1) + 1 = 2 ^ n := by omega
          calc (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1)
              = ((2 ^ n - 1) + 1) * 2 ^ (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = 2 ^ n * 2 ^ (n - 1) := by rw [this]
        rw [hpow2]; omega
      omega
    -- Partition `nz` into `W` (hyperplanes), `B` (non-hyperplanes of size `2^(n-1)`), `D` (deficient `δ c ≥ 1`)!
    let isW : Fin (2 ^ n) → Bool := fun c =>
      decide (subsetCard (sliceAt n T c) = 2 ^ (n - 1)) &&
      decide (subsetCard (avoidsDir n (sliceAt n T c)) = 2 ^ (n - 1))
    let isB : Fin (2 ^ n) → Bool := fun c =>
      decide (subsetCard (sliceAt n T c) = 2 ^ (n - 1)) &&
      decide (subsetCard (avoidsDir n (sliceAt n T c)) < 2 ^ (n - 1))
    let isD : Fin (2 ^ n) → Bool := fun c => decide (subsetCard (sliceAt n T c) < 2 ^ (n - 1))
    let W := nz.filter isW
    let B := nz.filter isB
    let D := nz.filter isD
    have hW_nd : W.Nodup := nodup_filter' _ _ hnz_nd
    -- Every `c ∈ nz` falls into EXACTLY ONE of `W, B, D`!
    have hpart_len : nz.length = W.length + B.length + D.length := by
      have hgo : ∀ l : List (Fin (2 ^ n)), (∀ c ∈ l, c ∈ nz) →
          l.length = (l.filter isW).length + (l.filter isB).length + (l.filter isD).length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u us ih =>
          intro hsub
          have hu_nz := hsub u List.mem_cons_self
          have hu0 := (hnz_mem u).mp hu_nz
          have hu_le := hTc_le_half u hu0
          have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem u hx))
          simp only [List.filter_cons, List.length_cons]
          by_cases heq : subsetCard (sliceAt n T u) = 2 ^ (n - 1)
          · have hav_le : subsetCard (avoidsDir n (sliceAt n T u)) ≤ 2 ^ (n - 1) := by
              have hcard2 : 2 * subsetCard (sliceAt n T u) = 2 ^ n := by rw [heq, hpow]
              have h1 := (avoids_card_le_and_hom hn1 (sliceAt n T u) hcard2 u (hTc_avoids_c u hu0)).1
              rw [heq] at h1; exact h1
            by_cases hav_eq : subsetCard (avoidsDir n (sliceAt n T u)) = 2 ^ (n - 1)
            · have hw : isW u = true := by simp [isW, heq, hav_eq]
              have hb : isB u = false := by simp [isB, hav_eq]
              have hd : isD u = false := by simp [isD, heq]
              rw [hw, hb, hd]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
            · have hav_lt : subsetCard (avoidsDir n (sliceAt n T u)) < 2 ^ (n - 1) := by omega
              have hw : isW u = false := by simp [isW, hav_eq]
              have hb : isB u = true := by simp [isB, heq, hav_lt]
              have hd : isD u = false := by simp [isD, heq]
              rw [hw, hb, hd]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
          · have hlt : subsetCard (sliceAt n T u) < 2 ^ (n - 1) := by omega
            have hw : isW u = false := by simp [isW, heq]
            have hb : isB u = false := by simp [isB, heq]
            have hd : isD u = true := by simp [isD, hlt]
            rw [hw, hb, hd]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
      exact hgo nz (fun _ h => h)
    -- `D.length ≤ Δ_nz`!
    have hD_le_Δ : D.length ≤ Δ_nz := by
      dsimp only [Δ_nz]
      have hp := sumN_partition δ isD nz
      have hD_ge : D.length ≤ sumN δ D := by
        have h1 := sumN_le (f := fun _ => 1) (g := δ) D (fun c hc => by
          have hlt : subsetCard (sliceAt n T c) < 2 ^ (n - 1) := of_decide_eq_true (List.mem_filter.mp hc).2
          dsimp only [δ]; omega)
        rw [sumN_const, Nat.mul_one] at h1; exact h1
      change sumN δ nz = sumN δ D + _ at hp; omega
    -- Directed avoided-pair degree `deg c` on `nz`!
    let ind : Fin (2 ^ n) → Fin (2 ^ n) → Nat := fun c1 c2 =>
      if decide (c1 ≠ c2) && avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
      then 1 else 0
    let deg : Fin (2 ^ n) → Nat := fun c => sumN (fun c' => ind c c') nz
    -- Upper bound on `deg c` for EVERY `c ∈ nz`!
    have hdeg_eq_av : ∀ c ∈ nz, subsetCard (sliceAt n T c) > 0 →
        deg c + 1 = subsetCard (avoidsDir n (sliceAt n T c)) := by
      intro c hc hposC
      have hc0 := (hnz_mem c).mp hc
      have havC := hTc_avoids_c c hc0
      have hav0 : avoidsDir n (sliceAt n T c) ⟨0, pow2_pos' n⟩ = false := by
        cases hfilt : (List.finRange (2 ^ n)).filter (sliceAt n T c) with
        | nil => unfold subsetCard at hposC; rw [hfilt] at hposC; simp at hposC
        | cons x0 _ =>
          have hm : x0 ∈ (List.finRange (2 ^ n)).filter (sliceAt n T c) := hfilt ▸ List.mem_cons_self
          have hx0 := (List.mem_filter.mp hm).2
          cases h0 : avoidsDir n (sliceAt n T c) ⟨0, pow2_pos' n⟩
          · rfl
          · exfalso
            have ha := List.all_eq_true.mp h0 x0 (List.mem_finRange x0)
            have hz : (⟨x0.val ^^^ 0, Nat.xor_lt_two_pow x0.isLt (pow2_pos' n)⟩ : Fin (2 ^ n)) = x0 :=
              Fin.ext (Nat.xor_zero _)
            rw [hz, hx0] at ha; simp at ha
      let shC : Fin (2 ^ n) → Fin (2 ^ n) := fun c' => ⟨c.val ^^^ c'.val, Nat.xor_lt_two_pow c.isLt c'.isLt⟩
      have hshC_inv : ∀ x, shC (shC x) = x := fun x => Fin.ext (xor_invol_left x.val c.val)
      have hshC_inj : ∀ x y, shC x = shC y → x = y := fun x y h => by
        have := congrArg shC h; rw [hshC_inv, hshC_inv] at this; exact this
      let L1 := (nz.filter fun c' => decide (c ≠ c') && avoidsDir n (sliceAt n T c) (shC c')).map shC
      let L2 := ((List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c))).filter (fun d => decide (d ≠ c))
      have hpermL : L1.Perm L2 := by
        rw [List.perm_ext_iff_of_nodup (nodup_map_inj' hshC_inj _ (nodup_filter' _ _ hnz_nd))
            (nodup_filter' _ _ (nodup_filter' _ _ (List.nodup_finRange _)))]
        intro d
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, hnz_mem]
        constructor
        · rintro ⟨c', ⟨hc'0, _, hav⟩, rfl⟩
          refine ⟨hav, fun hEq => hc'0 ?_⟩
          have hv : c.val ^^^ c'.val = c.val := congrArg Fin.val hEq
          exact xor_cancel_left' (c := c.val) (a := c'.val) (b := 0) (by rw [Nat.xor_zero]; exact hv)
        · rintro ⟨hav, hdne⟩
          refine ⟨shC d, ⟨?_, ?_, ?_⟩, hshC_inv d⟩
          · intro hz; exact hdne (Fin.ext (xor_eq_zero_iff'.mp hz).symm)
          · intro hEq
            have hd0 : d = ⟨0, pow2_pos' n⟩ := by
              have := congrArg shC hEq; rw [hshC_inv] at this
              rw [← this]; exact Fin.ext (xor_self_zero c.val)
            rw [hd0, hav0] at hav; cases hav
          · rw [hshC_inv]; exact hav
      have hdeg_L1 : deg c = L1.length := by
        dsimp only [deg, ind, L1, shC]; rw [List.length_map, sumN_filter_eq]
      have hc_in : c ∈ (List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c)) :=
        List.mem_filter.mpr ⟨List.mem_finRange c, havC⟩
      have hrem1 : ∀ l : List (Fin (2 ^ n)), l.Nodup → c ∈ l →
          (l.filter (fun d => decide (d ≠ c))).length + 1 = l.length := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons u us ih =>
          intro hnd' hm; rw [List.nodup_cons] at hnd'; simp only [List.filter_cons, List.length_cons]
          cases List.mem_cons.mp hm with
          | inl hcu =>
            rw [hcu]
            have hk : us.filter (fun d => decide (d ≠ u)) = us :=
              List.filter_eq_self.mpr (fun d hd => decide_eq_true (fun h => hnd'.1 (h ▸ hd)))
            rw [hk]; simp
          | inr hmem =>
            have hne : u ≠ c := fun h => hnd'.1 (h ▸ hmem)
            have hrec := ih hnd'.2 hmem; simp [hne]; omega
      have hL2 := hrem1 _ (nodup_filter' _ _ (List.nodup_finRange _)) hc_in
      rw [hdeg_L1, hpermL.length_eq]; exact hL2
    -- Pointwise degree upper bound across `W`, `B`, `D`!
    have hdeg_W : ∀ c ∈ W, deg c ≤ 2 ^ (n - 1) - 1 := by
      intro c hc
      have hf := List.mem_filter.mp hc
      simp only [isW, Bool.and_eq_true, decide_eq_true_eq] at hf
      have hposC : 0 < subsetCard (sliceAt n T c) := by rw [hf.2.1]; exact pow2_pos' (n - 1)
      have h := hdeg_eq_av c hf.1 hposC; omega
    have hdeg_B : ∀ c ∈ B, deg c + 2 ^ (n - 2) ≤ 2 ^ (n - 1) - 1 := by
      intro c hc
      have hf := List.mem_filter.mp hc
      simp only [isB, Bool.and_eq_true, decide_eq_true_eq] at hf
      have hc0 := (hnz_mem c).mp hf.1
      have hposC : 0 < subsetCard (sliceAt n T c) := by rw [hf.2.1]; exact pow2_pos' (n - 1)
      have hq := non_hyperplane_avoids_le_quarter hn (sliceAt n T c) hf.2.1 c (hTc_avoids_c c hc0) hf.2.2
      have h := hdeg_eq_av c hf.1 hposC
      have h2q : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        cases n with | zero => omega | succ m => cases m with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      have hpos2 : 1 ≤ 2 ^ (n - 2) := pow2_pos' (n - 2)
      omega
    have hdeg_D : ∀ c ∈ D, deg c ≤ 2 ^ (n - 1) - 1 + δ c := by
      intro c hc
      have hf := List.mem_filter.mp hc
      have hlt : subsetCard (sliceAt n T c) < 2 ^ (n - 1) := of_decide_eq_true hf.2
      by_cases hpos : 0 < subsetCard (sliceAt n T c)
      · have h1 := hdeg_eq_av c hf.1 hpos
        have h2 := card_add_avoids_le (sliceAt n T c) hpos
        dsimp only [δ]; omega
      · -- `|T_c| = 0`, so `δ c = 2^(n-1)` and `deg c ≤ |nz| - 1 = 2^n - 2 ≤ 2^(n-1) - 1 + 2^(n-1)`
        have h0 : subsetCard (sliceAt n T c) = 0 := by omega
        have hle : deg c ≤ nz.length := by
          dsimp only [deg, ind]
          have := sumN_le nz (f := fun c' => if decide (c ≠ c') && avoidsDir n (sliceAt n T c) ⟨c.val ^^^ c'.val, Nat.xor_lt_two_pow c.isLt c'.isLt⟩ then 1 else 0) (g := fun _ => 1) (fun _ _ => by split <;> omega)
          rw [sumN_const, Nat.mul_one] at this; exact this
        dsimp only [δ]; rw [hnz_len] at hle; rw [h0]; omega
    -- Over-covered pairs in `W`: `over u v := decide (u ≠ v) && avoids u (u⊕v) && avoids v (u⊕v)`
    let over : Fin (2 ^ n) → Fin (2 ^ n) → Bool := fun c1 c2 =>
      decide (c1 ≠ c2) &&
      avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩ &&
      avoidsDir n (sliceAt n T c2) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
    have hover_symm : ∀ x y, over x y = over y x := by
      intro x y; dsimp only [over]
      have hxc : (⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ : Fin (2 ^ n)) =
                 ⟨y.val ^^^ x.val, Nat.xor_lt_two_pow y.isLt x.isLt⟩ := Fin.ext (Nat.xor_comm x.val y.val)
      have hne : decide (x ≠ y) = decide (y ≠ x) := by by_cases h : x = y <;> simp [h, Ne.symm]
      rw [hxc, hne]; cases decide (y ≠ x) <;> cases avoidsDir n (sliceAt n T x) _ <;> cases avoidsDir n (sliceAt n T y) _ <;> rfl
    have hover_irr : ∀ x, over x x = false := fun x => by simp [over]
    let twoE0 := sumN (fun u => (W.filter (fun v => over u v)).length) W
    -- Double-counting lower bound: `(2^n - 1)*(2^n - 2) + twoE0 ≤ 2 * sumN deg nz`!
    have hdouble_lower : (2 ^ n - 1) * (2 ^ n - 2) + twoE0 ≤ 2 * sumN deg nz := by
      -- For every pair `(c1, c2) ∈ nz × nz`:
      -- `ind c1 c2 + ind c2 c1 ≥ (if c1 = c2 then 0 else 1) + (if isW c1 && isW c2 && over c1 c2 then 1 else 0)`!
      let base : Fin (2 ^ n) → Fin (2 ^ n) → Nat := fun c1 c2 => if c1 = c2 then 0 else 1
      let extra : Fin (2 ^ n) → Fin (2 ^ n) → Nat := fun c1 c2 => if isW c1 && isW c2 && over c1 c2 then 1 else 0
      have hcell : ∀ c1 ∈ nz, ∀ c2 ∈ nz, base c1 c2 + extra c1 c2 ≤ ind c1 c2 + ind c2 c1 := by
        intro c1 _ c2 _
        by_cases heq : c1 = c2
        · subst heq; simp [base, extra, ind, hover_irr]
        · have hcr := ap4Free_avoids_cross hTfree heq
          have hxc : (⟨c2.val ^^^ c1.val, Nat.xor_lt_two_pow c2.isLt c1.isLt⟩ : Fin (2 ^ n)) =
                     ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩ := Fin.ext (Nat.xor_comm c2.val c1.val)
          dsimp only [base, extra, ind, over]; rw [hxc]
          have hne21 : c2 ≠ c1 := Ne.symm heq
          let b1 := avoidsDir n (sliceAt n T c1) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
          let b2 := avoidsDir n (sliceAt n T c2) ⟨c1.val ^^^ c2.val, Nat.xor_lt_two_pow c1.isLt c2.isLt⟩
          have hcr' : b1 = true ∨ b2 = true := hcr
          change ((if c1 = c2 then 0 else 1) +
            if (isW c1 && isW c2 && (decide (c1 ≠ c2) && b1 && b2)) = true then 1 else 0) ≤
            (if (decide (c1 ≠ c2) && b1) = true then 1 else 0) +
            (if (decide (c2 ≠ c1) && b2) = true then 1 else 0)
          cases hb1 : b1 <;> cases hb2 : b2
          · rw [hb1, hb2] at hcr'; rcases hcr' with h | h <;> cases h
          · simp [heq, hne21]
          · simp [heq, hne21]
          · cases isW c1 <;> cases isW c2 <;> simp [heq, hne21]
      have htot := sumN_le nz (fun c1 hc1 => sumN_le nz (fun c2 hc2 => hcell c1 hc1 c2 hc2))
      have hLHS_split : sumN (fun c1 => sumN (fun c2 => base c1 c2 + extra c1 c2) nz) nz =
          sumN (fun c1 => sumN (fun c2 => base c1 c2) nz) nz +
          sumN (fun c1 => sumN (fun c2 => extra c1 c2) nz) nz := by
        rw [← sumN_add]; exact sumN_congr nz (fun c1 _ => sumN_add _ _ nz)
      have hRHS_eq : sumN (fun c1 => sumN (fun c2 => ind c1 c2 + ind c2 c1) nz) nz = 2 * sumN deg nz := by
        have h1 : sumN (fun c1 => sumN (fun c2 => ind c1 c2 + ind c2 c1) nz) nz =
            sumN (fun c1 => sumN (fun c2 => ind c1 c2) nz) nz +
            sumN (fun c1 => sumN (fun c2 => ind c2 c1) nz) nz := by
          rw [← sumN_add]; exact sumN_congr nz (fun c1 _ => sumN_add _ _ nz)
        rw [h1, sumN_swap nz nz (fun c1 c2 => ind c2 c1)]; dsimp only [deg]; omega
      have hbase_tot : sumN (fun c1 => sumN (fun c2 => base c1 c2) nz) nz = (2 ^ n - 1) * (2 ^ n - 2) := by
        have hrow : ∀ c1 ∈ nz, sumN (fun c2 => base c1 c2) nz = nz.length - 1 := by
          intro c1 hc1
          have haux : ∀ l : List (Fin (2 ^ n)), l.Nodup → c1 ∈ l →
              sumN (fun c2 => if c1 = c2 then 0 else 1) l + 1 = l.length := by
            intro l; induction l with
            | nil => intro _ hm; cases hm
            | cons u us ih =>
              intro hnd' hm; rw [List.nodup_cons] at hnd'; simp only [sumN, List.length_cons]
              cases List.mem_cons.mp hm with
              | inl heq =>
                subst heq
                have h1 : sumN (fun c2 => if c1 = c2 then 0 else 1) us = us.length := by
                  rw [sumN_congr (g := fun _ => 1) us (fun w hw => by simp [show c1 ≠ w from fun h => hnd'.1 (h ▸ hw)]),
                      sumN_const, Nat.mul_one]
                simp [h1]
              | inr hmem =>
                have hne : c1 ≠ u := fun h => hnd'.1 (h ▸ hmem)
                have hrec := ih hnd'.2 hmem; simp [hne]; omega
          have := haux nz hnz_nd hc1; dsimp only [base]; omega
        rw [sumN_congr nz hrow, sumN_const, hnz_len, show 2 ^ n - 1 - 1 = 2 ^ n - 2 by omega]
      have hextra_tot : sumN (fun c1 => sumN (fun c2 => extra c1 c2) nz) nz = twoE0 := by
        have houter : ∀ l : List (Fin (2 ^ n)),
            sumN (fun c1 => sumN (fun c2 => extra c1 c2) nz) l =
            sumN (fun c1 => (W.filter (fun c2 => over c1 c2)).length) (l.filter isW) := by
          intro l; induction l with
          | nil => rfl
          | cons u us ih =>
            simp only [sumN, List.filter_cons]
            cases hw : isW u
            · simp only [Bool.false_eq_true, ↓reduceIte, ← ih]
              have hz : sumN (fun c2 => extra u c2) nz = 0 := by
                rw [sumN_congr (g := fun _ => 0) nz (fun c2 _ => by simp [extra, hw]), sumN_const, Nat.mul_zero]
              omega
            · simp only [↓reduceIte, sumN, ← ih]
              congr 1
              have hinner : ∀ m : List (Fin (2 ^ n)),
                  sumN (fun c2 => extra u c2) m = ((m.filter isW).filter (fun c2 => over u c2)).length := by
                intro m; induction m with
                | nil => rfl
                | cons v vs ihm =>
                  dsimp only [sumN]; rw [List.filter_cons]
                  cases hv : isW v
                  · have he0 : extra u v = 0 := by simp [extra, hw, hv]
                    rw [he0, Nat.zero_add]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihm
                  · have hev : extra u v = if over u v = true then 1 else 0 := by simp [extra, hw, hv]
                    rw [hev]; simp only [↓reduceIte, List.filter_cons]
                    cases over u v <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ihm] <;> omega
              exact hinner nz
        exact houter nz
      rw [hLHS_split, hRHS_eq, hbase_tot, hextra_tot] at htot; exact htot
    -- Upper bound on `sumN deg nz` by summing over `W`, `B`, `D`!
    have hsum_deg_upper : sumN deg nz + B.length * 2 ^ (n - 2) ≤ (2 ^ n - 1) * (2 ^ (n - 1) - 1) + Δ_nz := by
      have hsplit_all : ∀ l : List (Fin (2 ^ n)), (∀ c ∈ l, c ∈ nz) →
          sumN deg l = sumN deg (l.filter isW) + sumN deg (l.filter isB) + sumN deg (l.filter isD) := by
        intro l; induction l with
        | nil => intro _; simp [sumN]
        | cons u us ih =>
          intro hsub
          have hu_nz := hsub u List.mem_cons_self
          have hu0 := (hnz_mem u).mp hu_nz
          have hu_le := hTc_le_half u hu0
          have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem u hx))
          simp only [List.filter_cons, sumN]
          by_cases heq : subsetCard (sliceAt n T u) = 2 ^ (n - 1)
          · have hav_le : subsetCard (avoidsDir n (sliceAt n T u)) ≤ 2 ^ (n - 1) := by
              have hcard2 : 2 * subsetCard (sliceAt n T u) = 2 ^ n := by rw [heq, hpow]
              have h1 := (avoids_card_le_and_hom hn1 (sliceAt n T u) hcard2 u (hTc_avoids_c u hu0)).1
              rw [heq] at h1; exact h1
            by_cases hav_eq : subsetCard (avoidsDir n (sliceAt n T u)) = 2 ^ (n - 1)
            · have hw : isW u = true := by simp [isW, heq, hav_eq]
              have hb : isB u = false := by simp [isB, hav_eq]
              have hd : isD u = false := by simp [isD, heq]
              rw [hw, hb, hd]; simp only [↓reduceIte, Bool.false_eq_true, sumN]; omega
            · have hav_lt : subsetCard (avoidsDir n (sliceAt n T u)) < 2 ^ (n - 1) := by omega
              have hw : isW u = false := by simp [isW, hav_eq]
              have hb : isB u = true := by simp [isB, heq, hav_lt]
              have hd : isD u = false := by simp [isD, heq]
              rw [hw, hb, hd]; simp only [↓reduceIte, Bool.false_eq_true, sumN]; omega
          · have hlt : subsetCard (sliceAt n T u) < 2 ^ (n - 1) := by omega
            have hw : isW u = false := by simp [isW, heq]
            have hb : isB u = false := by simp [isB, heq]
            have hd : isD u = true := by simp [isD, hlt]
            rw [hw, hb, hd]; simp only [↓reduceIte, Bool.false_eq_true, sumN]; omega
      have hsp := hsplit_all nz (fun _ h => h)
      have hW_sum : sumN deg W ≤ W.length * (2 ^ (n - 1) - 1) := by
        have := sumN_le W hdeg_W; rwa [sumN_const] at this
      have hB_sum : sumN deg B + B.length * 2 ^ (n - 2) ≤ B.length * (2 ^ (n - 1) - 1) := by
        have := sumN_le B hdeg_B
        rw [sumN_add, sumN_const, sumN_const] at this; exact this
      have hD_sum : sumN deg D ≤ D.length * (2 ^ (n - 1) - 1) + Δ_nz := by
        have h1 := sumN_le D hdeg_D
        rw [sumN_add, sumN_const] at h1
        have h2 : sumN δ D ≤ Δ_nz := by
          dsimp only [Δ_nz]; have hp := sumN_partition δ isD nz; change sumN δ nz = sumN δ D + _ at hp; omega
        omega
      have hmul_sum : W.length * (2 ^ (n - 1) - 1) + B.length * (2 ^ (n - 1) - 1) + D.length * (2 ^ (n - 1) - 1) =
          (2 ^ n - 1) * (2 ^ (n - 1) - 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← hpart_len, hnz_len]
      change sumN deg nz = sumN deg W + sumN deg B + sumN deg D at hsp
      omega
    -- Combine double-counting bounds: `twoE0 + 2 * B.length * 2^(n-2) ≤ 2 * Δ_nz`!
    have hprod_id : 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1)) = (2 ^ n - 1) * (2 ^ n - 2) := by
      have h2e : 2 * (2 ^ (n - 1) - 1) = 2 ^ n - 2 := by have := pow2_pos' (n - 1); omega
      calc 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1))
          = (2 ^ n - 1) * (2 * (2 ^ (n - 1) - 1)) := by ac_rfl
        _ = (2 ^ n - 1) * (2 ^ n - 2) := by rw [h2e]
    have hbudget : twoE0 + 2 * (B.length * 2 ^ (n - 2)) ≤ 2 * Δ_nz := by omega
    -- Extract pure skew-tournament `U ⊆ W` via `independent_subset_of_edges`!
    obtain ⟨U, hU_nd, hU_sub, hU_ind, hU_card⟩ := independent_subset_of_edges over hover_symm hover_irr W hW_nd
    -- Every `u ∈ W` is an affine hyperplane, so its `avoidsDir` is linear `parityDot n (a u)`!
    let a : Fin (2 ^ n) → Nat := fun c =>
      bitMask (fun i =>
        if hi : 1 <<< i < 2 ^ n then avoidsDir n (sliceAt n T c) ⟨1 <<< i, hi⟩ else false) n
    have ha_dot : ∀ u ∈ W, ∀ x : Fin (2 ^ n),
        avoidsDir n (sliceAt n T u) x = parityDot n (a u) x.val := by
      intro u hu x
      have hf := List.mem_filter.mp hu
      simp only [isW, Bool.and_eq_true, decide_eq_true_eq] at hf
      have hu0 := (hnz_mem u).mp hf.1
      have hcard2 : 2 * subsetCard (sliceAt n T u) = 2 ^ n := by rw [hf.2.1, hpow]
      have havC := hTc_avoids_c u hu0
      have havEq : subsetCard (avoidsDir n (sliceAt n T u)) = subsetCard (sliceAt n T u) := by
        rw [hf.2.2, hf.2.1]
      have hhom := (avoids_card_le_and_hom hn1 (sliceAt n T u) hcard2 u havC).2 havEq
      let χ : Nat → Bool := fun z => if hz : z < 2 ^ n then avoidsDir n (sliceAt n T u) ⟨z, hz⟩ else false
      have h0 : χ 0 = false := by
        have hs := hhom ⟨0, pow2_pos' n⟩ ⟨0, pow2_pos' n⟩
        simp only [Nat.xor_zero] at hs
        have hz : avoidsDir n (sliceAt n T u) ⟨0, pow2_pos' n⟩ = false := by
          cases h : avoidsDir n (sliceAt n T u) ⟨0, pow2_pos' n⟩ <;> simp_all
        simp [χ, pow2_pos' n, hz]
      have hxor : ∀ y1 y2, y1 < 2 ^ n → y2 < 2 ^ n → χ (y1 ^^^ y2) = xor (χ y1) (χ y2) := by
        intro y1 y2 hy1 hy2
        simp only [χ, hy1, hy2, Nat.xor_lt_two_pow hy1 hy2, ↓reduceDIte]
        exact hhom ⟨y1, hy1⟩ ⟨y2, hy2⟩
      have hdot := hom_eq_parityDot n χ h0 hxor x.val x.isLt
      simpa [χ, a, x.isLt] using hdot
    -- On `U`, EVERY distinct pair `(u, v)` has `⟨a u, v⟩ ⊕ ⟨a v, u⟩ = true`!
    have hU_tourn : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
        xor (parityDot n (a u) v.val) (parityDot n (a v) u.val) = true := by
      intro u hu v hv hne
      have huW := hU_sub u hu; have hvW := hU_sub v hv
      have hu0 := (hnz_mem u).mp (List.mem_filter.mp huW).1
      have hv0 := (hnz_mem v).mp (List.mem_filter.mp hvW).1
      have hcr := ap4Free_avoids_cross hTfree hne
      have hnotBoth := hU_ind u hu v hv
      dsimp only [over] at hnotBoth
      have h1 : avoidsDir n (sliceAt n T u) ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ =
          xor (parityDot n (a u) u.val) (parityDot n (a u) v.val) := by
        rw [ha_dot u huW, parityDot_xor_right]
      have h2 : avoidsDir n (sliceAt n T v) ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ =
          xor (parityDot n (a v) u.val) (parityDot n (a v) v.val) := by
        rw [ha_dot v hvW, parityDot_xor_right]
      have hd1 : parityDot n (a u) u.val = true := (ha_dot u huW u).symm.trans (hTc_avoids_c u hu0)
      have hd2 : parityDot n (a v) v.val = true := (ha_dot v hvW v).symm.trans (hTc_avoids_c v hv0)
      have hcr' : avoidsDir n (sliceAt n T u) ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ = true ∨
                  avoidsDir n (sliceAt n T v) ⟨u.val ^^^ v.val, Nat.xor_lt_two_pow u.isLt v.isLt⟩ = true := hcr
      rw [h1, h2, hd1, hd2] at hcr' hnotBoth
      cases p1 : parityDot n (a u) v.val <;> cases p2 : parityDot n (a v) u.val <;>
        simp [hne, p1, p2] at hcr' hnotBoth ⊢
    -- Apply `skew_tournament_card_le`!
    have hU_le : U.length ≤ 2 * n + 1 :=
      skew_tournament_card_le U hU_nd a (fun u _ => bitMask_lt _ n) hU_tourn
    -- Finish in 3 lines of pure arithmetic!
    have h2pos : 1 ≤ 2 ^ (n - 2) := pow2_pos' (n - 2)
    have hB_le : B.length ≤ B.length * 2 ^ (n - 2) := by
      have := Nat.mul_le_mul_left B.length h2pos; simpa using this
    change 2 * W.length ≤ 2 * U.length + twoE0 at hU_card
    have hfinal_Δ : 2 ^ n - 1 ≤ 2 * n + 1 + 2 * Δ_nz := by
      have h1 : 2 * (2 ^ n - 1) ≤ 2 * (2 * n + 1) + twoE0 + 2 * B.length + 2 * D.length := by
        rw [← hnz_len, hpart_len]; omega
      omega
    -- Therefore `2 * Δ_nz ≥ 2^n - 2 - 2n = 2*(2^(n-1) - n - 1)`, so `subsetCard T ≤ 2^(2n-1) + n + 1`!
    change subsetCard T ≤ 2 ^ (2 * n - 1) + n + 1
    omega

/-! ## Section 5. Concrete Corollaries & Exact Sharpness at `n = 3` -/

/-- **New Record Order-256 Upper Bound**: `α_4((ℤ/4ℤ)^4) ≤ 133` (sharpening `136` and `135`). -/
theorem upper_Z4Pow4_133 : (Z4Pow 4).UpperBound 133 := by
  intro S hfree
  have h := z4Pow_exponential_surplus_collapse (n := 4) (by decide) S hfree
  change subsetCard S ≤ 133 at h; exact h

/-- **New Record Order-1024 Upper Bound**: `α_4((ℤ/4ℤ)^5) ≤ 518` (sharpening `528` and `527` by `-9`). -/
theorem upper_Z4Pow5_518 : (Z4Pow 5).UpperBound 518 := by
  intro S hfree
  have h := z4Pow_exponential_surplus_collapse (n := 5) (by decide) S hfree
  change subsetCard S ≤ 518 at h; exact h

/-- **Order-`4^{10}` Collapse**: `α_4((ℤ/4ℤ)^{10}) ≤ 524,299` (erasing 501 of the 512 surplus). -/
theorem upper_Z4Pow10_524299 : (Z4Pow 10).UpperBound 524299 := by
  intro S hfree
  have h := z4Pow_exponential_surplus_collapse (n := 10) (by decide) S hfree
  change subsetCard S ≤ 524299 at h; exact h

/-- **Exact Sharpness at `n = 3`**: `2^(2*3 - 1) + 3 + 1 = 36 = α_4((ℤ/4ℤ)^3)`. -/
theorem z4Pow3_sharp_boundary :
    Z4xZ4xZ4.ExactMax 36 ∧ 2 ^ (2 * 3 - 1) + 3 + 1 = 36 :=
  ⟨exact_Z4xZ4xZ4, by decide⟩

/-! ## Section 6. Record Order-256 Lower Witness `α_4((ℤ/4ℤ)^4) ≥ 128` (Palindromic 16-Hyperplane Lift) -/

/-- Canonical palindromic odd-weight normal vectors on `F_2^4` lifting the `Z_4^3` 7-tournament
    to 16 half-size hyperplanes (`S_c = S_{c ⊕ 15}`, exact cardinality `16 × 8 = 128`). -/
def z4Pow4Normal (c : Fin 16) : Nat :=
  match c.val with
  | 0  => 8  | 1  => 1  | 2  => 7  | 3  => 2
  | 4  => 13 | 5  => 14 | 6  => 11 | 7  => 4
  | 8  => 4  | 9  => 11 | 10 => 14 | 11 => 13
  | 12 => 2  | 13 => 7  | 14 => 1  | _  => 8

/-- Explicit 128-element 4-AP-free subset of `(ℤ/4ℤ)^4` (`256` elements). -/
def z4Pow4Witness128 (x : Fin (2 ^ 4 * 2 ^ 4)) : Bool :=
  !(parityDot 4 (z4Pow4Normal ⟨z4C' 4 x, z4C'_lt 4 x⟩) (z4V' 4 x))

private theorem z4Pow4Normal_covers_all_pairs :
    ∀ c0 c1 : Fin 16, c0 ≠ c1 →
      parityDot 4 (z4Pow4Normal c0) (c0.val ^^^ c1.val) = true ∨
      parityDot 4 (z4Pow4Normal c1) (c0.val ^^^ c1.val) = true := by
  decide

private theorem z4Pow4Witness128_slice_card :
    ∀ c : Fin 16, subsetCard (sliceAt 4 z4Pow4Witness128 c) = 8 := by
  decide

private theorem z4Pow4Witness128_card : subsetCard z4Pow4Witness128 = 128 := by
  rw [subsetCard_eq_sumN_slices 4 z4Pow4Witness128]
  rw [sumN_congr (g := fun _ => 8) (List.finRange 16) (fun c _ => z4Pow4Witness128_slice_card c),
      sumN_const, List.length_finRange]

/-- **New Record Order-256 Lower Bound (`lower_Z4Pow4_128`)**:
    `α_4((ℤ/4ℤ)^4) ≥ 128 = 2^7` (strictly beating the prior `120` witness by `+8`, and narrowing
    the zero-Mathlib Lean bracket to **`128 ≤ α_4((ℤ/4ℤ)^4) ≤ 133`**)! -/
theorem lower_Z4Pow4_128 : (Z4Pow 4).LowerBound 128 := by
  refine ⟨z4Pow4Witness128, ?_, z4Pow4Witness128_card⟩
  rintro ⟨a, g, m0, m1, m2, m3, _, d02, _, _, _, _⟩
  let c0 := z4C' 4 a; let v0 := z4V' 4 a
  let d  := z4C' 4 g; let w  := z4V' 4 g
  have hc0 : c0 < 2 ^ 4 := z4C'_lt 4 a
  have hv0 : v0 < 2 ^ 4 := z4V'_lt 4 a
  have hd_lt : d < 2 ^ 4 := z4C'_lt 4 g
  have hw_lt : w < 2 ^ 4 := z4V'_lt 4 g
  have ha_eq : a = z4Pack' 4 c0 v0 hc0 hv0 := (z4Pack'_eta 4 a).symm
  have hg_eq : g = z4Pack' 4 d w hd_lt hw_lt := (z4Pack'_eta 4 g).symm
  let c1 := c0 ^^^ d
  let v1 := v0 ^^^ w ^^^ (c0 &&& d)
  have hc1 : c1 < 2 ^ 4 := Nat.xor_lt_two_pow hc0 hd_lt
  have hv1 : v1 < 2 ^ 4 := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv0 hw_lt)
    (Nat.lt_of_le_of_lt Nat.and_le_left hc0)
  have ht1 : (Z4Pow 4).mul a g = z4Pack' 4 c1 v1 hc1 hv1 := by
    calc (Z4Pow 4).mul a g
        = (Z4Pow 4).mul (z4Pack' 4 c0 v0 hc0 hv0) (z4Pack' 4 d w hd_lt hw_lt) := by rw [← ha_eq, ← hg_eq]
      _ = z4Pack' 4 c1 v1 hc1 hv1 := z4Pow_mul_pack' 4 c0 v0 d w hc0 hv0 hd_lt hw_lt
  have hv2_eq : v1 ^^^ w ^^^ (c1 &&& d) = v0 ^^^ d := by
    dsimp only [v1, c1]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases v0.testBit i <;> cases w.testBit i <;> cases c0.testBit i <;> cases d.testBit i <;> rfl
  have hc2_eq : c1 ^^^ d = c0 := xor_invol_right c0 d
  have ht2 : (Z4Pow 4).mul ((Z4Pow 4).mul a g) g =
      z4Pack' 4 c0 (v0 ^^^ d) hc0 (Nat.xor_lt_two_pow hv0 hd_lt) := by
    calc (Z4Pow 4).mul ((Z4Pow 4).mul a g) g
        = (Z4Pow 4).mul (z4Pack' 4 c1 v1 hc1 hv1) (z4Pack' 4 d w hd_lt hw_lt) := by rw [ht1, ← hg_eq]
      _ = z4Pack' 4 c0 (v0 ^^^ d) hc0 (Nat.xor_lt_two_pow hv0 hd_lt) := by
          rw [z4Pow_mul_pack']; exact z4Pack'_ext hc2_eq hv2_eq
  have hv3_eq : (v0 ^^^ d) ^^^ w ^^^ (c0 &&& d) = v1 ^^^ d := by
    dsimp only [v1]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases v0.testBit i <;> cases w.testBit i <;> cases c0.testBit i <;> cases d.testBit i <;> rfl
  have ht3 : (Z4Pow 4).mul ((Z4Pow 4).mul ((Z4Pow 4).mul a g) g) g =
      z4Pack' 4 c1 (v1 ^^^ d) hc1 (Nat.xor_lt_two_pow hv1 hd_lt) := by
    calc (Z4Pow 4).mul ((Z4Pow 4).mul ((Z4Pow 4).mul a g) g) g
        = (Z4Pow 4).mul (z4Pack' 4 c0 (v0 ^^^ d) hc0 (Nat.xor_lt_two_pow hv0 hd_lt)) (z4Pack' 4 d w hd_lt hw_lt) := by
          rw [ht2, ← hg_eq]
      _ = z4Pack' 4 c1 (v1 ^^^ d) hc1 (Nat.xor_lt_two_pow hv1 hd_lt) := by
          rw [z4Pow_mul_pack']; exact z4Pack'_ext rfl hv3_eq
  have hd_ne : d ≠ 0 := by
    intro hd0; apply d02
    rw [ht2]; exact ha_eq.trans (z4Pack'_ext rfl (by rw [hd0, Nat.xor_zero]))
  have hc01_ne : (⟨c0, hc0⟩ : Fin 16) ≠ ⟨c1, hc1⟩ := by
    intro heq
    have hval : c0 = c0 ^^^ d := congrArg Fin.val heq
    have : d = 0 := xor_cancel_left' (c := c0) (by rw [Nat.xor_zero]; exact hval.symm)
    exact hd_ne this
  have hpack_eval : ∀ (c v : Nat) (hc : c < 2 ^ 4) (hv : v < 2 ^ 4),
      z4Pow4Witness128 (z4Pack' 4 c v hc hv) = !(parityDot 4 (z4Pow4Normal ⟨c, hc⟩) v) := by
    intro c v hc hv; unfold z4Pow4Witness128
    have hce : (⟨z4C' 4 (z4Pack' 4 c v hc hv), z4C'_lt 4 (z4Pack' 4 c v hc hv)⟩ : Fin 16) = ⟨c, hc⟩ :=
      Fin.ext (z4C'_pack 4 c v hc hv)
    rw [hce, z4V'_pack]
  have hp0 : parityDot 4 (z4Pow4Normal ⟨c0, hc0⟩) v0 = false := by
    unfold z4Pow4Witness128 at m0; simpa [Bool.not_eq_true'] using m0
  have hp2 : parityDot 4 (z4Pow4Normal ⟨c0, hc0⟩) (v0 ^^^ d) = false := by
    rw [ht2, hpack_eval] at m2; simpa [Bool.not_eq_true'] using m2
  have hp1 : parityDot 4 (z4Pow4Normal ⟨c1, hc1⟩) v1 = false := by
    rw [ht1, hpack_eval] at m1; simpa [Bool.not_eq_true'] using m1
  have hp3 : parityDot 4 (z4Pow4Normal ⟨c1, hc1⟩) (v1 ^^^ d) = false := by
    rw [ht3, hpack_eval] at m3; simpa [Bool.not_eq_true'] using m3
  have hd0 : parityDot 4 (z4Pow4Normal ⟨c0, hc0⟩) d = false := by
    rw [parityDot_xor_right, hp0, Bool.false_xor] at hp2; exact hp2
  have hd1 : parityDot 4 (z4Pow4Normal ⟨c1, hc1⟩) d = false := by
    rw [parityDot_xor_right, hp1, Bool.false_xor] at hp3; exact hp3
  have hcov := z4Pow4Normal_covers_all_pairs ⟨c0, hc0⟩ ⟨c1, hc1⟩ hc01_ne
  have hxor_d : c0 ^^^ c1 = d := xor_invol_left d c0
  dsimp only at hcov; rw [hxor_d, hd0, hd1] at hcov
  rcases hcov with h | h <;> cases h

/-- **Tightened Order-256 Bracket (`z4Pow4_bracket_128_133`)**:
    `128 ≤ α_4((ℤ/4ℤ)^4) ≤ 133`, unconditionally kernel-checked in zero-Mathlib Lean 4.35.0! -/
theorem z4Pow4_bracket_128_133 : (Z4Pow 4).LowerBound 128 ∧ (Z4Pow 4).UpperBound 133 :=
  ⟨lower_Z4Pow4_128, upper_Z4Pow4_133⟩

end Z4SurplusCollapse
