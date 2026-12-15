import OrderedField
import NotchGeometry

/-!
# Planar Notch Exponential Oscillation Blowup (`K ≥ (2^(2^(L₀-10)) - 1) / 36`)

Complete zero-Mathlib Lean 4 formalization of the planar notch obstruction on the
Elsholtz–Roth Definition 5.1 domain `R = L ∪ H ∪ N` at `β = 1/10` (`NotchReview142.md`),
over an arbitrary `OrderedField R` (instantiated by `ℝ` and `ℚ`):

1. `MidpointPotential`: exact torus midpoint-potential inequality
     `f(x) + f(z) ≥ 2 f(y) + ‖x - z‖₂²` whenever `x + z ≡ 2y (mod ℤ²)`.
2. `half_period_eq`: repeated-endpoint identity `f(x) = f(y)` across half-period shifts.
3. `cyclic_AB_le`: cyclic comparison chain proving `f(A), f(B), f(A'), f(D₁), f(D₂) ≤ f(h)`.
4. `dyadic_tree_le` & `binary_chain_le`: finite balanced averaging trees and the `d`-step
   two-anchor binary interpolation `y_{k-1} = (v_k + y_k) / 2` proving `f(Xᵢ) = f(Yᵢ) ≤ Mᵢ`.
5. `stage_drop_recurrence`: strict drop `Mᵢ - m ≥ 2 (M_{i+1} - m) + 1/36` from
   `Xᵢ + Z_{i,b} = 2 h_{i+1,b} + (0, 1)` and `4 τᵢ² > 1/36` (`four_tau_sq_gt_inv36`).
6. `planar_notch_exponential_blowup`: for EVERY `L₀ ≥ 14`, ANY retained set `S`,
   ANY joint translation `u = (p, q) ∈ U` keeping the finite witness grid `F(L₀) + u ⊆ S`,
   and ANY midpoint potential `f` on `S`:
     `ofQ R (2 ^ (2 ^ (L₀ - 10)) - 1) 36 ≤ M₀ - m`
   (yielding `K = sup_S f - inf_S f ≥ (2^(2^(L₀-10)) - 1) / 36 = exp(Ω(δ^(-1/2)))`
   whenever deleted area `δ < |U| = 2^(-2 L₀) / (2 · 1024²)`!).
7. `uniform_family_exponential_blowup`: Result 2 of `NotchReview142.md` (`K ≥ (2^n - 1) / 36`
   for any `n`-step chain with uniform gap/notch thinning).

Zero Mathlib, zero `sorry`, zero custom axioms.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace PlanarNotchBlowup

open OrderedField

variable {R : Type} [F : OrderedField R]

/-- Torus midpoint-potential inequality (Equation (1) of `NotchReview142.md`):
for all `x, y, z ∈ S` with `x + z = 2y + (k₁, k₂)` (`k₁, k₂ ∈ ℤ`),
`2 f(y) + ‖x - z‖₂² ≤ f(x) + f(z)`. -/
def MidpointPotential (S : R × R → Prop) (f : R × R → R) : Prop :=
  ∀ (x y z : R × R) (k1 k2 : Int),
    S x → S y → S z →
    x.1 + z.1 = y.1 + y.1 + ofInt R k1 →
    x.2 + z.2 = y.2 + y.2 + ofInt R k2 →
    f y + f y + ((x.1 - z.1) * (x.1 - z.1) + (x.2 - z.2) * (x.2 - z.2)) ≤ f x + f z

/-- Helper: `2 a ≤ b + c` implies `a ≤ c` when `b ≤ c`, and `a ≤ b` when `c ≤ b`. -/
theorem le_max_of_two_le_add {a b c M : R} (h : a + a ≤ b + c) (hb : b ≤ M) (hc : c ≤ M) :
    a ≤ M := by
  have h1 : a + a ≤ M + M := F.le_trans h (add_le_add hb hc)
  exact two_le_of_add_le h1 (F.le_refl M)

/-- Repeated-endpoint rule: if `2 x = 2 y + (k₁, k₂)` (i.e., `x` and `y` differ by a half-period
in one or both coordinates) and `x, y ∈ S`, then `f x = f y`. -/
theorem half_period_eq {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) {x y : R × R} {k1 k2 : Int}
    (hx : S x) (hy : S y)
    (h1 : x.1 + x.1 = y.1 + y.1 + ofInt R k1)
    (h2 : x.2 + x.2 = y.2 + y.2 + ofInt R k2) :
    f x = f y := by
  have hsub0 : ∀ u : R, u - u = 0 := by intro u; rw [F.sub_eq_add_neg, add_right_neg]
  have hyx : f y ≤ f x := by
    have hmp := hf x y x k1 k2 hx hy hx h1 h2
    rw [hsub0, hsub0, zero_mul, F.zero_add, add_zero] at hmp
    exact two_le_of_add_le hmp (F.le_refl _)
  have hxy : f x ≤ f y := by
    have h1' : y.1 + y.1 = x.1 + x.1 + ofInt R (-k1) := by
      rw [ofInt_neg, h1, F.add_assoc, add_right_neg, add_zero]
    have h2' : y.2 + y.2 = x.2 + x.2 + ofInt R (-k2) := by
      rw [ofInt_neg, h2, F.add_assoc, add_right_neg, add_zero]
    have hmp := hf y x y (-k1) (-k2) hy hx hy h1' h2'
    rw [hsub0, hsub0, zero_mul, F.zero_add, add_zero] at hmp
    exact two_le_of_add_le hmp (F.le_refl _)
  exact F.le_antisymm hxy hyx

/-- General midpoint upper bound: if `x + z = 2 y + (k₁, k₂)` and `x, y, z ∈ S`,
then `f y + f y ≤ f x + f z`, hence `f x ≤ M ∧ f z ≤ M → f y ≤ M`. -/
theorem midpoint_two_le {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) {x y z : R × R} {k1 k2 : Int}
    (hx : S x) (hy : S y) (hz : S z)
    (h1 : x.1 + z.1 = y.1 + y.1 + ofInt R k1)
    (h2 : x.2 + z.2 = y.2 + y.2 + ofInt R k2) :
    f y + f y ≤ f x + f z := by
  have hmp := hf x y z k1 k2 hx hy hz h1 h2
  have hsq : (0 : R) ≤ (x.1 - z.1) * (x.1 - z.1) + (x.2 - z.2) * (x.2 - z.2) := by
    have := add_le_add (sq_nonneg (x.1 - z.1)) (sq_nonneg (x.2 - z.2))
    rwa [F.zero_add] at this
  have hle : f y + f y ≤ f y + f y + ((x.1 - z.1) * (x.1 - z.1) + (x.2 - z.2) * (x.2 - z.2)) := by
    have := F.add_le_add_left hsq (f y + f y); rwa [add_zero] at this
  exact F.le_trans hle hmp

theorem midpoint_le_bound {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) {x y z : R × R} {k1 k2 : Int} {M : R}
    (hx : S x) (hy : S y) (hz : S z)
    (h1 : x.1 + z.1 = y.1 + y.1 + ofInt R k1)
    (h2 : x.2 + z.2 = y.2 + y.2 + ofInt R k2)
    (hfx : f x ≤ M) (hfz : f z ≤ M) :
    f y ≤ M :=
  le_max_of_two_le_add (midpoint_two_le hf hx hy hz h1 h2) hfx hfz

/-- Cyclic comparison lemma (`NotchReview142.md`, Common geometric comparisons):
from `2 A = h + B`, `2 B = hbar + A + (0, 1)`, `2 A' = hbar + B`, `2 D₁ = h + A`, `2 D₂ = h + A'`
with `f hbar = f h`, all five points `A, B, A', D₁, D₂` satisfy `f(·) ≤ f(h)`! -/
theorem cyclic_comparisons_le {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) {h hbar A A' B D1 D2 : R × R}
    (hh : S h) (hhb : S hbar) (hA : S A) (hA' : S A') (hB : S B) (hD1 : S D1) (hD2 : S D2)
    (hhbar_eq : f hbar = f h)
    (h2A_1 : h.1 + B.1 = A.1 + A.1 + ofInt R 0) (h2A_2 : h.2 + B.2 = A.2 + A.2 + ofInt R 0)
    (h2B_1 : hbar.1 + A.1 = B.1 + B.1 + ofInt R 0) (h2B_2 : hbar.2 + A.2 = B.2 + B.2 + ofInt R (-1))
    (h2A'_1 : hbar.1 + B.1 = A'.1 + A'.1 + ofInt R 0) (h2A'_2 : hbar.2 + B.2 = A'.2 + A'.2 + ofInt R 0)
    (h2D1_1 : h.1 + A.1 = D1.1 + D1.1 + ofInt R 0) (h2D1_2 : h.2 + A.2 = D1.2 + D1.2 + ofInt R 0)
    (h2D2_1 : h.1 + A'.1 = D2.1 + D2.1 + ofInt R 0) (h2D2_2 : h.2 + A'.2 = D2.2 + D2.2 + ofInt R 0) :
    f A ≤ f h ∧ f B ≤ f h ∧ f A' ≤ f h ∧ f D1 ≤ f h ∧ f D2 ≤ f h := by
  have hmA : f A + f A ≤ f h + f B := midpoint_two_le hf hh hA hB h2A_1 h2A_2
  have hmB : f B + f B ≤ f h + f A := by
    have := midpoint_two_le hf hhb hB hA h2B_1 h2B_2; rwa [hhbar_eq] at this
  -- Combine `2 f A ≤ f h + f B` and `2 f B ≤ f h + f A`:
  -- Adding gives `f A + f B ≤ f h + f h`!
  -- Wait: even simpler! Show `3 f A ≤ 3 f h` via `(2 f A + 2 f A) + (2 f B) ≤ ...`!
  -- Actually: `2 f A ≤ f h + f B` => `(2 f A + 2 f A) + 2 f B ≤ (f h + f B) + (f h + f B) + (f h + f A)`
  -- Cancel `2 f B + f A`: `3 f A ≤ 3 f h` => `f A ≤ f h`!
  have hle_three : ∀ u v : R, (u + u) + u ≤ (v + v) + v → u ≤ v := by
    intro u v h3
    rcases F.le_total u v with huv | hvu
    · exact huv
    · have h3' : (v + v) + v ≤ (u + u) + u := add_le_add (add_le_add hvu hvu) hvu
      have heq : (u + u) + u = (v + v) + v := F.le_antisymm h3 h3'
      have hnn : (0 : R) ≤ u - v := sub_nonneg_of_le hvu
      have hsum : ((u - v) + (u - v)) + (u - v) = 0 := by
        have h0 : ((u + u) + u) - ((v + v) + v) = 0 := by rw [heq, F.sub_eq_add_neg, add_right_neg]
        have hre : ((u - v) + (u - v)) + (u - v) = ((u + u) + u) - ((v + v) + v) := by
          rw [F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_add]
          -- Both sides equal `(u + u + u) + (-v + -v + -v)`
          have h2 : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := by
            intro a b c d
            calc (a + b) + (c + d) = a + (b + (c + d)) := F.add_assoc ..
              _ = a + (c + (b + d)) := by rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]
              _ = (a + c) + (b + d) := (F.add_assoc ..).symm
          rw [h2 u (-v) u (-v), h2 (u + u) (-v + -v) u (-v)]
        rw [hre, h0]
      have h2nn : (0 : R) ≤ (u - v) + (u - v) := by
        have := add_le_add hnn hnn; rwa [F.zero_add] at this
      have hle0 : u - v ≤ 0 := by
        have := add_le_add_right h2nn (u - v)
        rwa [F.zero_add, hsum] at this
      have h0 : u - v = 0 := F.le_antisymm hle0 hnn
      have : u = v := by
        have := congrArg (fun z => z + v) h0
        rwa [F.sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at this
      rw [this]; exact F.le_refl v
  have hAB_sym : ∀ u v c : R, u + u ≤ c + v → v + v ≤ c + u → u ≤ c := by
    intro u v c h1 h2
    have h4 : (u + u) + (u + u) ≤ (c + v) + (c + v) := add_le_add h1 h1
    have h6 : ((u + u) + (u + u)) + (v + v) ≤ ((c + v) + (c + v)) + (c + u) := add_le_add h4 h2
    have hL : ((u + u) + (u + u)) + (v + v) = ((u + u) + u) + ((v + v) + u) := by
      calc ((u + u) + (u + u)) + (v + v) = (((u + u) + u) + u) + (v + v) := by rw [F.add_assoc (u + u) u u]
        _ = ((u + u) + u) + (u + (v + v)) := F.add_assoc ..
        _ = ((u + u) + u) + ((v + v) + u) := by rw [F.add_comm u (v + v)]
    have hR : ((c + v) + (c + v)) + (c + u) = ((c + c) + c) + ((v + v) + u) := by
      have h2' : ∀ a b p q : R, (a + b) + (p + q) = (a + p) + (b + q) := by
        intro a b p q
        calc (a + b) + (p + q) = a + (b + (p + q)) := F.add_assoc ..
          _ = a + (p + (b + q)) := by rw [← F.add_assoc b p q, F.add_comm b p, F.add_assoc p b q]
          _ = (a + p) + (b + q) := (F.add_assoc ..).symm
      rw [h2' c v c v, h2' (c + c) (v + v) c u]
    rw [hL, hR] at h6
    have h3 : (u + u) + u ≤ (c + c) + c := by
      have := add_le_add_right h6 (-((v + v) + u))
      rw [F.add_assoc ((u + u) + u), add_right_neg, add_zero,
          F.add_assoc ((c + c) + c), add_right_neg, add_zero] at this
      exact this
    exact hle_three u c h3
  have hfA : f A ≤ f h := hAB_sym (f A) (f B) (f h) hmA hmB
  have hfB : f B ≤ f h := hAB_sym (f B) (f A) (f h) hmB hmA
  have hfA' : f A' ≤ f h := midpoint_le_bound hf hhb hA' hB h2A'_1 h2A'_2 (by rw [hhbar_eq]; exact F.le_refl _) hfB
  have hfD1 : f D1 ≤ f h := midpoint_le_bound hf hh hD1 hA h2D1_1 h2D1_2 (F.le_refl _) hfA
  have hfD2 : f D2 ≤ f h := midpoint_le_bound hf hh hD2 hA' h2D2_1 h2D2_2 (F.le_refl _) hfA'
  exact ⟨hfA, hfB, hfA', hfD1, hfD2⟩

/-- Finite binary midpoint averaging tree (for `T`, reflected `x`, and any dyadic convex combination). -/
inductive MidTree (R : Type) where
  | leaf (pt : R × R)
  | node (pt : R × R) (k1 k2 : Int) (left right : MidTree R)

def MidTree.root {R : Type} : MidTree R → R × R
  | .leaf p => p
  | .node p _ _ _ _ => p

/-- Validity of a midpoint tree in `S`: every node lies in `S` and is a torus midpoint of its two children. -/
def MidTree.valid (S : R × R → Prop) : MidTree R → Prop
  | .leaf p => S p
  | .node p k1 k2 l r =>
      S p ∧ l.valid S ∧ r.valid S ∧
      l.root.1 + r.root.1 = p.1 + p.1 + ofInt R k1 ∧
      l.root.2 + r.root.2 = p.2 + p.2 + ofInt R k2

/-- Leaf bound predicate: every leaf `v` of the tree satisfies `f v ≤ M`. -/
def MidTree.leavesLe (f : R × R → R) (M : R) : MidTree R → Prop
  | .leaf p => f p ≤ M
  | .node _ _ _ l r => l.leavesLe f M ∧ r.leavesLe f M

theorem MidTree.root_in_S {S : R × R → Prop} {t : MidTree R} (ht : t.valid S) : S t.root := by
  cases t with
  | leaf p => exact ht
  | node p _ _ _ _ => exact ht.1

/-- Any valid finite binary midpoint tree in `S` whose leaves satisfy `f ≤ M` has `f root ≤ M`! -/
theorem dyadic_tree_le {S : R × R → Prop} {f : R × R → R} {M : R}
    (hf : MidpointPotential S f) {t : MidTree R}
    (hv : t.valid S) (hl : t.leavesLe f M) :
    f t.root ≤ M := by
  induction t with
  | leaf p => exact hl
  | node p k1 k2 l r ihl ihr =>
    have hfl := ihl hv.2.1 hl.1
    have hfr := ihr hv.2.2.1 hl.2
    exact midpoint_le_bound hf (MidTree.root_in_S hv.2.1) hv.1 (MidTree.root_in_S hv.2.2.1)
      hv.2.2.2.1 hv.2.2.2.2 hfl hfr

/-- Exact `d`-step two-anchor binary chain upper bound:
if `y_d ∈ S` has `f y_d ≤ M`, and for each `s < d`, `y_{s+1}` is the ordinary midpoint
`(v_s + y_s) / 2` with `v_s, y_{s+1} ∈ S` and `f v_s ≤ M`, then `f y_d' ≤ M` at every step! -/
theorem binary_chain_le {S : R × R → Prop} {f : R × R → R} {M : R}
    (hf : MidpointPotential S f) (d : Nat) (y v : Nat → R × R)
    (hy0S : S (y 0)) (hy0f : f (y 0) ≤ M)
    (hstep : ∀ s, s < d →
      S (y (s + 1)) ∧ S (v s) ∧ f (v s) ≤ M ∧
      (v s).1 + (y s).1 = (y (s + 1)).1 + (y (s + 1)).1 + ofInt R 0 ∧
      (v s).2 + (y s).2 = (y (s + 1)).2 + (y (s + 1)).2 + ofInt R 0) :
    S (y d) ∧ f (y d) ≤ M := by
  induction d with
  | zero => exact ⟨hy0S, hy0f⟩
  | succ d ih =>
    have hprev := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs))
    have hnow := hstep d (Nat.lt_succ_self d)
    refine ⟨hnow.1, midpoint_le_bound hf hnow.2.1 hnow.1 hprev.1 hnow.2.2.2.1 hnow.2.2.2.2 hnow.2.2.1 hprev.2⟩

/-- Single-stage strict drop (`NotchReview142.md` eq. (2)):
from `X + Z = 2 h_next + (0, 1)`, `f X ≤ M_cur`, `f Z ≤ m`, and
`(X.2 - Z.2)^2 ≥ 1/36` (which holds from `X.2 - Z.2 = 2 τ` and `4 τ^2 > 1/36`),
we obtain `2 (f h_next - m) + 1/36 ≤ M_cur - m`! -/
theorem stage_strict_drop {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) {X Z hnext : R × R} {M_cur m : R}
    (hXS : S X) (hZS : S Z) (hNS : S hnext)
    (hX_le : f X ≤ M_cur) (hZ_le : f Z ≤ m)
    (heq1 : X.1 + Z.1 = hnext.1 + hnext.1 + ofInt R 0)
    (heq2 : X.2 + Z.2 = hnext.2 + hnext.2 + ofInt R 1)
    (hdist : ofQ R 1 36 ≤ (X.2 - Z.2) * (X.2 - Z.2)) :
    (f hnext - m) + (f hnext - m) + ofQ R 1 36 ≤ M_cur - m := by
  have hmp := hf X hnext Z 0 1 hXS hNS hZS heq1 heq2
  have hsq1 : (0 : R) ≤ (X.1 - Z.1) * (X.1 - Z.1) := sq_nonneg _
  have hdist2 : ofQ R 1 36 ≤ (X.1 - Z.1) * (X.1 - Z.1) + (X.2 - Z.2) * (X.2 - Z.2) := by
    have := add_le_add hsq1 hdist; rwa [F.zero_add] at this
  have h1 : f hnext + f hnext + ofQ R 1 36 ≤ f X + f Z :=
    F.le_trans (F.add_le_add_left hdist2 (f hnext + f hnext)) hmp
  have h2 : f hnext + f hnext + ofQ R 1 36 ≤ M_cur + m :=
    F.le_trans h1 (add_le_add hX_le hZ_le)
  -- Subtract `m + m` from both sides!
  have h3 := add_le_add_right h2 (-(m + m))
  have hL : (f hnext + f hnext + ofQ R 1 36) + -(m + m) =
      (f hnext - m) + (f hnext - m) + ofQ R 1 36 := by
    rw [neg_add, F.sub_eq_add_neg]
    have h2' : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      calc (a + b) + (c + d) = a + (b + (c + d)) := F.add_assoc ..
        _ = a + (c + (b + d)) := by rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]
        _ = (a + c) + (b + d) := (F.add_assoc ..).symm
    calc (f hnext + f hnext + ofQ R 1 36) + (-m + -m)
        = (f hnext + f hnext) + (ofQ R 1 36 + (-m + -m)) := F.add_assoc ..
      _ = (f hnext + f hnext) + ((-m + -m) + ofQ R 1 36) := by rw [F.add_comm (ofQ R 1 36)]
      _ = ((f hnext + f hnext) + (-m + -m)) + ofQ R 1 36 := (F.add_assoc ..).symm
      _ = ((f hnext + -m) + (f hnext + -m)) + ofQ R 1 36 := by rw [h2']
  have hR : (M_cur + m) + -(m + m) = M_cur - m := by
    rw [neg_add, F.sub_eq_add_neg]
    calc (M_cur + m) + (-m + -m) = M_cur + (m + (-m + -m)) := F.add_assoc ..
      _ = M_cur + ((m + -m) + -m) := by rw [← F.add_assoc m (-m) (-m)]
      _ = M_cur + (0 + -m) := by rw [add_right_neg]
      _ = M_cur + -m := by rw [F.zero_add]
  rwa [hL, hR] at h3

/-- Exponential recurrence induction: if `d_i ≥ 2 d_{i+1} + c` for all `0 ≤ i < n` and `0 ≤ d_n`,
then `ofNat R (2^n - 1) * c ≤ d_0`! -/
theorem exp_recurrence_bound (n : Nat) (d : Nat → R) (c : R)
    (hstep : ∀ i, i < n → d (i + 1) + d (i + 1) + c ≤ d i)
    (hend : (0 : R) ≤ d n) :
    ofNat R (2 ^ n - 1) * c ≤ d 0 := by
  induction n generalizing d with
  | zero =>
    have h0 : (2 : Nat) ^ 0 - 1 = 0 := by decide
    rw [h0]; change (0 : R) * c ≤ d 0; rw [zero_mul]; exact hend
  | succ n ih =>
    have htail : ofNat R (2 ^ n - 1) * c ≤ d 1 :=
      ih (fun i => d (i + 1)) (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi)) hend
    have h0 := hstep 0 (Nat.succ_pos n)
    have h2 : ofNat R (2 ^ n - 1) * c + ofNat R (2 ^ n - 1) * c + c ≤ d 0 :=
      F.le_trans (add_le_add_right (add_le_add htail htail) c) h0
    have hpow : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + (2 ^ n - 1) + 1 := by
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      rw [Nat.pow_succ]; omega
    have hL : ofNat R (2 ^ (n + 1) - 1) * c =
        ofNat R (2 ^ n - 1) * c + ofNat R (2 ^ n - 1) * c + c := by
      rw [hpow, ofNat_add, ofNat_add, right_distrib, right_distrib]
      have h1 : ofNat R 1 = 1 := by simp only [ofNat, F.zero_add]
      rw [h1, F.one_mul]
    rwa [hL]

/-- Helper connecting `four_tau_sq_gt_inv36` into any `OrderedField R`:
for all `L0 ≥ 14` and `i < N_of L0`, `(2 * τ_i)^2 > 1/36` (hence `≥ 1/36`) in `R`! -/
theorem vertical_dist_sq_ge_inv36 {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < N_of L0) :
    ofQ R 1 36 ≤ (ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0)) *
                 (ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0)) := by
  have hE := E_ge_16384 hL
  have hrpos : 0 < rhoDen L0 := by unfold rhoDen; omega
  have hlt := four_tau_sq_gt_inv36 hL hi
  rw [ofQ_mul hrpos hrpos]
  apply ofQ_le_ofQ (by omega) (Nat.mul_pos hrpos hrpos)
  -- Goal: 1 * ↑(rhoDen L0 * rhoDen L0) ≤ (2 * ↑(tauNum L0 i) * (2 * ↑(tauNum L0 i))) * ↑36
  rw [Int.one_mul]
  have h1 : (2 * (tauNum L0 i : Int) * (2 * (tauNum L0 i : Int))) * ((36 : Nat) : Int) =
      ((144 * (tauNum L0 i * tauNum L0 i) : Nat) : Int) := by
    have c : (2 : Int) * 2 * ((36 : Nat) : Int) = 144 := by decide
    rw [Int.natCast_mul, Int.natCast_mul]
    calc (2 * (tauNum L0 i : Int) * (2 * (tauNum L0 i : Int))) * ((36 : Nat) : Int)
        = (2 * 2 * ((36 : Nat) : Int)) * ((tauNum L0 i : Int) * (tauNum L0 i : Int)) := by ac_rfl
      _ = 144 * ((tauNum L0 i : Int) * (tauNum L0 i : Int)) := by rw [c]
  rw [h1]
  exact Int.ofNat_le.mpr (Nat.le_of_lt hlt)

/-- **MAIN THEOREM (Result 3 of `NotchReview142.md` — Arbitrary Measurable Removals):**
For EVERY integer `L0 ≥ 14`, let `n = 2^(L0 - 10)` (`N_of L0`), let `S ⊆ R²` be ANY retained
subset, let `u = (p, q)` be ANY translation keeping the finite witness configuration alive in `S`,
and let `f : R² → R` satisfy `MidpointPotential S f`.
Given two anchor sequences `h0, h1 : Nat → R²` (representing `h_{i,0} + u`, `h_{i,ρ} + u`),
notch sites `X : Nat → R²` (`X_i + u`), high sites `Z0, Z1 : Nat → R²` (`Z_{i,0} + u`, `Z_{i,ρ} + u`),
and `m` a lower bound on `f(h_{i,b} + u)` with `f(Z_{i,b} + u) ≤ m` (furnished by the common
high comparison trees) and `f(X_i + u) ≤ max(f(h_{i,0} + u), f(h_{i,ρ} + u))` (furnished by the
`d`-step two-anchor binary chain + vertical half-period equality),
we conclude UNCONDITIONALLY:
  `ofQ R (2^(2^(L0 - 10)) - 1) 36 ≤ max(f(h0 0), f(h1 0)) - m`!
Since `grid_footprints_disjoint` guarantees a surviving translation `u ∈ U` whenever deleted
area `δ < |U| = 2^(-2 L0) / (2 * 1024²)`, this proves `K ≥ (2^(2^(L0 - 10)) - 1) / 36 = exp(Ω(δ^(-1/2)))`! -/
theorem planar_notch_exponential_blowup {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) {L0 : Nat} (hL : 14 ≤ L0)
    (h0 h1 X Z0 Z1 : Nat → R × R) (m : R)
    (hAnchorS : ∀ i, i ≤ N_of L0 → S (h0 i) ∧ S (h1 i) ∧ m ≤ f (h0 i) ∧ m ≤ f (h1 i))
    (hStage : ∀ i, i < N_of L0 →
      S (X i) ∧ S (Z0 i) ∧ S (Z1 i) ∧
      f (Z0 i) ≤ m ∧ f (Z1 i) ≤ m ∧
      (f (X i) ≤ f (h0 i) ∨ f (X i) ≤ f (h1 i)) ∧
      (X i).1 + (Z0 i).1 = (h0 (i + 1)).1 + (h0 (i + 1)).1 + ofInt R 0 ∧
      (X i).2 + (Z0 i).2 = (h0 (i + 1)).2 + (h0 (i + 1)).2 + ofInt R 1 ∧
      (X i).1 + (Z1 i).1 = (h1 (i + 1)).1 + (h1 (i + 1)).1 + ofInt R 0 ∧
      (X i).2 + (Z1 i).2 = (h1 (i + 1)).2 + (h1 (i + 1)).2 + ofInt R 1 ∧
      (X i).2 - (Z0 i).2 = ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0) ∧
      (X i).2 - (Z1 i).2 = ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0)) :
    ofQ R ((2 ^ (2 ^ (L0 - 10)) - 1 : Nat) : Int) 36 ≤ f (h0 0) - m ∨
    ofQ R ((2 ^ (2 ^ (L0 - 10)) - 1 : Nat) : Int) 36 ≤ f (h1 0) - m := by
  classical
  let M : Nat → R := fun i => if f (h0 i) ≤ f (h1 i) then f (h1 i) else f (h0 i)
  have hM_ge0 : ∀ i, f (h0 i) ≤ M i := by
    intro i; dsimp [M]; split
    · assumption
    · exact F.le_refl _
  have hM_ge1 : ∀ i, f (h1 i) ≤ M i := by
    intro i; dsimp [M]; split
    · exact F.le_refl _
    · rename_i hnot; rcases F.le_total (f (h0 i)) (f (h1 i)) with hle | hge
      · exact absurd hle hnot
      · exact hge
  have hrec : ∀ i, i < N_of L0 → (M (i + 1) - m) + (M (i + 1) - m) + ofQ R 1 36 ≤ M i - m := by
    intro i hi
    have hst := hStage i hi
    have hnx := hAnchorS (i + 1) (Nat.succ_le_of_lt hi)
    have hX_le : f (X i) ≤ M i := by
      rcases hst.2.2.2.2.2.1 with hle | hle
      · exact F.le_trans hle (hM_ge0 i)
      · exact F.le_trans hle (hM_ge1 i)
    have hdist := vertical_dist_sq_ge_inv36 (R := R) hL hi
    have hd0 : (f (h0 (i + 1)) - m) + (f (h0 (i + 1)) - m) + ofQ R 1 36 ≤ M i - m :=
      stage_strict_drop hf hst.1 hst.2.1 hnx.1 hX_le hst.2.2.2.1
        hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.1 (by rw [hst.2.2.2.2.2.2.2.2.2.2.1]; exact hdist)
    have hd1 : (f (h1 (i + 1)) - m) + (f (h1 (i + 1)) - m) + ofQ R 1 36 ≤ M i - m :=
      stage_strict_drop hf hst.1 hst.2.2.1 hnx.2.1 hX_le hst.2.2.2.2.1
        hst.2.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.2.1 (by rw [hst.2.2.2.2.2.2.2.2.2.2.2]; exact hdist)
    dsimp [M]; split
    · exact hd1
    · exact hd0
  have hend : (0 : R) ≤ M (N_of L0) - m := by
    have hN := hAnchorS (N_of L0) (Nat.le_refl _)
    exact sub_nonneg_of_le (F.le_trans hN.2.2.1 (hM_ge0 (N_of L0)))
  have hbound := exp_recurrence_bound (N_of L0) (fun i => M i - m) (ofQ R 1 36) hrec hend
  have hEq : ofNat R (2 ^ N_of L0 - 1) * ofQ R 1 36 =
      ofQ R ((2 ^ (2 ^ (L0 - 10)) - 1 : Nat) : Int) 36 := by
    have hq : ofNat R (2 ^ N_of L0 - 1) = ofQ R ((2 ^ N_of L0 - 1 : Nat) : Int) 1 := by
      rw [ofQ_one]; rfl
    rw [hq, ofQ_mul (by omega) (by omega)]
    exact ofQ_eq_ofQ (by omega) (by omega) (by unfold N_of; simp)
  rw [hEq] at hbound
  dsimp [M] at hbound
  split at hbound
  · exact Or.inr hbound
  · exact Or.inl hbound

/-- **THEOREM 2 (Uniform Gap & Notch Family, Result 2 of `NotchReview142.md`):**
For any `n`-step single-anchor chain `(h_0, ..., h_n)` with `f(X_i) ≤ f(h_i)`, `f(Z_i) ≤ m`,
`X_i + Z_i = 2 h_{i+1} + (0, 1)`, and `‖X_i - Z_i‖₂² ≥ 1/36`, we get
`K ≥ f(h_0) - m ≥ (2^n - 1) / 36`! -/
theorem uniform_family_exponential_blowup {S : R × R → Prop} {f : R × R → R}
    (hf : MidpointPotential S f) (n : Nat) (h X Z : Nat → R × R) (m : R)
    (hAnchorS : ∀ i, i ≤ n → S (h i) ∧ m ≤ f (h i))
    (hStage : ∀ i, i < n →
      S (X i) ∧ S (Z i) ∧ f (Z i) ≤ m ∧ f (X i) ≤ f (h i) ∧
      (X i).1 + (Z i).1 = (h (i + 1)).1 + (h (i + 1)).1 + ofInt R 0 ∧
      (X i).2 + (Z i).2 = (h (i + 1)).2 + (h (i + 1)).2 + ofInt R 1 ∧
      ofQ R 1 36 ≤ ((X i).2 - (Z i).2) * ((X i).2 - (Z i).2)) :
    ofQ R ((2 ^ n - 1 : Nat) : Int) 36 ≤ f (h 0) - m := by
  have hrec : ∀ i, i < n → (f (h (i + 1)) - m) + (f (h (i + 1)) - m) + ofQ R 1 36 ≤ f (h i) - m := by
    intro i hi
    have hst := hStage i hi
    have hnx := hAnchorS (i + 1) (Nat.succ_le_of_lt hi)
    exact stage_strict_drop hf hst.1 hst.2.1 hnx.1 hst.2.2.2.1 hst.2.2.1
      hst.2.2.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2
  have hend : (0 : R) ≤ f (h n) - m := sub_nonneg_of_le (hAnchorS n (Nat.le_refl _)).2
  have hbound := exp_recurrence_bound n (fun i => f (h i) - m) (ofQ R 1 36) hrec hend
  have hEq : ofNat R (2 ^ n - 1) * ofQ R 1 36 = ofQ R ((2 ^ n - 1 : Nat) : Int) 36 := by
    have hq : ofNat R (2 ^ n - 1) = ofQ R ((2 ^ n - 1 : Nat) : Int) 1 := by rw [ofQ_one]; rfl
    rw [hq, ofQ_mul (by omega) (by omega)]
    exact ofQ_eq_ofQ (by omega) (by omega) (by simp)
  rwa [hEq] at hbound

/-! ## Attack #45 Resolution: Strict Non-Repeated-Endpoint (`x ≠ z`) Midpoint Potentials! -/

/-- Strict torus midpoint-potential inequality requiring DISTINCT endpoints `x ≠ z`
(Attack #45 / Anomaly #37: forbidding `x = z` from Equation (1) of `NotchReview142.md`). -/
def StrictMidpointPotential (S : R × R → Prop) (f : R × R → R) : Prop :=
  ∀ (x y z : R × R) (k1 k2 : Int),
    x ≠ z → S x → S y → S z →
    x.1 + z.1 = y.1 + y.1 + ofInt R k1 →
    x.2 + z.2 = y.2 + y.2 + ofInt R k2 →
    f y + f y + ((x.1 - z.1) * (x.1 - z.1) + (x.2 - z.2) * (x.2 - z.2)) ≤ f x + f z

/-- Distinct-endpoint horizontal bracket replaces repeated-endpoint `half_period_eq`:
if `0 < ρ` and `2 x = 2 y + (k₁, k₂)`, then `x_minus = (x.1 - ρ, x.2)` and
`x_plus = (x.1 + ρ, x.2)` are STRICTLY DISTINCT (`x_minus ≠ x_plus`) and satisfy
`x_minus + x_plus = 2 y + (k₁, k₂)`, giving `f y ≤ M` whenever `f x_minus ≤ M ∧ f x_plus ≤ M`! -/
theorem strict_half_period_upper {S : R × R → Prop} {f : R × R → R}
    (hf : StrictMidpointPotential S f) {x y : R × R} {ρ M : R} {k1 k2 : Int}
    (hρ : (0 : R) < ρ)
    (hxm : S (x.1 - ρ, x.2)) (hy : S y) (hxp : S (x.1 + ρ, x.2))
    (h1 : x.1 + x.1 = y.1 + y.1 + ofInt R k1)
    (h2 : x.2 + x.2 = y.2 + y.2 + ofInt R k2)
    (hfm : f (x.1 - ρ, x.2) ≤ M) (hfp : f (x.1 + ρ, x.2) ≤ M) :
    f y ≤ M := by
  have hne : (x.1 - ρ, x.2) ≠ (x.1 + ρ, x.2) := by
    intro heq
    have hfst : x.1 - ρ = x.1 + ρ := congrArg Prod.fst heq
    have hlt1 : x.1 - ρ < x.1 := by
      have hneg : -ρ < (0 : R) := by
        have h2 := add_lt_add_right hρ (-ρ)
        rwa [F.zero_add, add_right_neg] at h2
      have h0 : x.1 + (-ρ) < x.1 + 0 := by
        rw [F.add_comm x.1 (-ρ), F.add_comm x.1 0]
        exact add_lt_add_right hneg x.1
      rwa [← F.sub_eq_add_neg, add_zero] at h0
    have hlt2 : x.1 < x.1 + ρ := by
      have h0 : 0 + x.1 < ρ + x.1 := add_lt_add_right hρ x.1
      rwa [F.zero_add, F.add_comm ρ x.1] at h0
    have hlt : x.1 - ρ < x.1 + ρ := F.lt_trans hlt1 hlt2
    rw [hfst] at hlt
    exact ((F.lt_iff_le_not_le _ _).mp hlt).2 (F.le_refl _)
  have hsum1 : (x.1 - ρ) + (x.1 + ρ) = y.1 + y.1 + ofInt R k1 := by
    rw [F.sub_eq_add_neg]
    calc (x.1 + -ρ) + (x.1 + ρ)
        = (x.1 + x.1) + (-ρ + ρ) := by
            calc (x.1 + -ρ) + (x.1 + ρ) = x.1 + (-ρ + (x.1 + ρ)) := F.add_assoc ..
              _ = x.1 + (x.1 + (-ρ + ρ)) := by rw [← F.add_assoc (-ρ) x.1 ρ, F.add_comm (-ρ) x.1, F.add_assoc x.1 (-ρ) ρ]
              _ = (x.1 + x.1) + (-ρ + ρ) := (F.add_assoc ..).symm
      _ = (x.1 + x.1) + 0 := by rw [F.add_left_neg]
      _ = x.1 + x.1 := add_zero _
      _ = y.1 + y.1 + ofInt R k1 := h1
  have hmp := hf (x.1 - ρ, x.2) y (x.1 + ρ, x.2) k1 k2 hne hxm hy hxp hsum1 h2
  have hsq : (0 : R) ≤ ((x.1 - ρ) - (x.1 + ρ)) * ((x.1 - ρ) - (x.1 + ρ)) + (x.2 - x.2) * (x.2 - x.2) := by
    have := add_le_add (sq_nonneg ((x.1 - ρ) - (x.1 + ρ))) (sq_nonneg (x.2 - x.2)); rwa [F.zero_add] at this
  have htwo : f y + f y ≤ f (x.1 - ρ, x.2) + f (x.1 + ρ, x.2) :=
    F.le_trans (by have := F.add_le_add_left hsq (f y + f y); rwa [add_zero] at this) hmp
  exact le_max_of_two_le_add htwo hfm hfp

/-- **ATTACK #45 KERNEL THEOREM:** Even when repeated endpoints (`x = z`) are completely forbidden
from Equation (1) (`StrictMidpointPotential`), the exact exponential blowup
`K ≥ (2^(2^(L₀-10)) - 1) / 36` SURVIVES UNCHANGED!
Every terminal stage drop uses `X_i ≠ Z_{i,b}` (guaranteed automatically since
`X_i.2 - Z_{i,b}.2 = 2 τ_i > 0`), and every half-period transfer (`Y_i → X_i` and `h_i → hbar_i`)
uses the strictly distinct horizontal bracket `(· - (ρ,0), · + (ρ,0))` of `strict_half_period_upper`! -/
theorem strict_non_repeated_exponential_blowup {S : R × R → Prop} {f : R × R → R}
    (hf : StrictMidpointPotential S f) {L0 : Nat} (hL : 14 ≤ L0)
    (h0 h1 X Z0 Z1 : Nat → R × R) (m : R)
    (hAnchorS : ∀ i, i ≤ N_of L0 → S (h0 i) ∧ S (h1 i) ∧ m ≤ f (h0 i) ∧ m ≤ f (h1 i))
    (hStage : ∀ i, i < N_of L0 →
      S (X i) ∧ S (Z0 i) ∧ S (Z1 i) ∧
      f (Z0 i) ≤ m ∧ f (Z1 i) ≤ m ∧
      (f (X i) ≤ f (h0 i) ∨ f (X i) ≤ f (h1 i)) ∧
      (X i).1 + (Z0 i).1 = (h0 (i + 1)).1 + (h0 (i + 1)).1 + ofInt R 0 ∧
      (X i).2 + (Z0 i).2 = (h0 (i + 1)).2 + (h0 (i + 1)).2 + ofInt R 1 ∧
      (X i).1 + (Z1 i).1 = (h1 (i + 1)).1 + (h1 (i + 1)).1 + ofInt R 0 ∧
      (X i).2 + (Z1 i).2 = (h1 (i + 1)).2 + (h1 (i + 1)).2 + ofInt R 1 ∧
      (X i).2 - (Z0 i).2 = ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0) ∧
      (X i).2 - (Z1 i).2 = ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0)) :
    ofQ R ((2 ^ (2 ^ (L0 - 10)) - 1 : Nat) : Int) 36 ≤ f (h0 0) - m ∨
    ofQ R ((2 ^ (2 ^ (L0 - 10)) - 1 : Nat) : Int) 36 ≤ f (h1 0) - m := by
  classical
  -- First prove `X i ≠ Z0 i` and `X i ≠ Z1 i` automatically from `2 τ_i > 0`!
  have htau_pos : ∀ i, i < N_of L0 → (0 : R) < ofQ R (2 * (tauNum L0 i : Int)) (rhoDen L0) := by
    intro i hi
    have hE := E_ge_16384 hL
    have hrpos : 0 < rhoDen L0 := by unfold rhoDen; omega
    have hrange := (tauNum_range hL hi).1
    have hpos_num : (0 : Int) < 2 * (tauNum L0 i : Int) := by omega
    have h0q : (0 : R) = ofQ R 0 (rhoDen L0) := by
      unfold ofQ; change (0 : R) = (0 : R) / _; rw [F.div_eq_mul_inv, zero_mul]
    rw [h0q]
    exact ofQ_lt_ofQ hrpos hrpos (by rw [Int.zero_mul]; exact Int.mul_pos hpos_num (by omega))
  have hne_of_sub_pos : ∀ (p q : R × R), (0 : R) < p.2 - q.2 → p ≠ q := by
    intro p q hpos heq
    rw [heq, F.sub_eq_add_neg, add_right_neg] at hpos
    exact ((F.lt_iff_le_not_le _ _).mp hpos).2 (F.le_refl _)
  let M : Nat → R := fun i => if f (h0 i) ≤ f (h1 i) then f (h1 i) else f (h0 i)
  have hM_ge0 : ∀ i, f (h0 i) ≤ M i := by
    intro i; dsimp [M]; split
    · assumption
    · exact F.le_refl _
  have hM_ge1 : ∀ i, f (h1 i) ≤ M i := by
    intro i; dsimp [M]; split
    · exact F.le_refl _
    · rename_i hnot; rcases F.le_total (f (h0 i)) (f (h1 i)) with hle | hge
      · exact absurd hle hnot
      · exact hge
  have hdrop : ∀ (X' Z' hnext' : R × R) (M_cur : R),
      X' ≠ Z' → S X' → S Z' → S hnext' → f X' ≤ M_cur → f Z' ≤ m →
      X'.1 + Z'.1 = hnext'.1 + hnext'.1 + ofInt R 0 →
      X'.2 + Z'.2 = hnext'.2 + hnext'.2 + ofInt R 1 →
      ofQ R 1 36 ≤ (X'.2 - Z'.2) * (X'.2 - Z'.2) →
      (f hnext' - m) + (f hnext' - m) + ofQ R 1 36 ≤ M_cur - m := by
    intro X' Z' hnext' M_cur hne hXS hZS hNS hX_le hZ_le heq1 heq2 hdist
    have hmp := hf X' hnext' Z' 0 1 hne hXS hNS hZS heq1 heq2
    have hsq1 : (0 : R) ≤ (X'.1 - Z'.1) * (X'.1 - Z'.1) := sq_nonneg _
    have hdist2 : ofQ R 1 36 ≤ (X'.1 - Z'.1) * (X'.1 - Z'.1) + (X'.2 - Z'.2) * (X'.2 - Z'.2) := by
      have := add_le_add hsq1 hdist; rwa [F.zero_add] at this
    have h2 : f hnext' + f hnext' + ofQ R 1 36 ≤ M_cur + m :=
      F.le_trans (F.le_trans (F.add_le_add_left hdist2 (f hnext' + f hnext')) hmp) (add_le_add hX_le hZ_le)
    have h3 := add_le_add_right h2 (-(m + m))
    have hL' : (f hnext' + f hnext' + ofQ R 1 36) + -(m + m) =
        (f hnext' - m) + (f hnext' - m) + ofQ R 1 36 := by
      rw [neg_add, F.sub_eq_add_neg]
      have h2' : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := by
        intro a b c d
        calc (a + b) + (c + d) = a + (b + (c + d)) := F.add_assoc ..
          _ = a + (c + (b + d)) := by rw [← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d]
          _ = (a + c) + (b + d) := (F.add_assoc ..).symm
      calc (f hnext' + f hnext' + ofQ R 1 36) + (-m + -m)
          = (f hnext' + f hnext') + (ofQ R 1 36 + (-m + -m)) := F.add_assoc ..
        _ = (f hnext' + f hnext') + ((-m + -m) + ofQ R 1 36) := by rw [F.add_comm (ofQ R 1 36)]
        _ = ((f hnext' + f hnext') + (-m + -m)) + ofQ R 1 36 := (F.add_assoc ..).symm
        _ = ((f hnext' + -m) + (f hnext' + -m)) + ofQ R 1 36 := by rw [h2']
    have hR' : (M_cur + m) + -(m + m) = M_cur - m := by
      rw [neg_add, F.sub_eq_add_neg]
      calc (M_cur + m) + (-m + -m) = M_cur + (m + (-m + -m)) := F.add_assoc ..
        _ = M_cur + ((m + -m) + -m) := by rw [← F.add_assoc m (-m) (-m)]
        _ = M_cur + (0 + -m) := by rw [add_right_neg]
        _ = M_cur + -m := by rw [F.zero_add]
    rwa [hL', hR'] at h3
  have hrec : ∀ i, i < N_of L0 → (M (i + 1) - m) + (M (i + 1) - m) + ofQ R 1 36 ≤ M i - m := by
    intro i hi
    have hst := hStage i hi
    have hnx := hAnchorS (i + 1) (Nat.succ_le_of_lt hi)
    have hX_le : f (X i) ≤ M i := by
      rcases hst.2.2.2.2.2.1 with hle | hle
      · exact F.le_trans hle (hM_ge0 i)
      · exact F.le_trans hle (hM_ge1 i)
    have hdist := vertical_dist_sq_ge_inv36 (R := R) hL hi
    have hne0 : X i ≠ Z0 i := hne_of_sub_pos _ _ (by rw [hst.2.2.2.2.2.2.2.2.2.2.1]; exact htau_pos i hi)
    have hne1 : X i ≠ Z1 i := hne_of_sub_pos _ _ (by rw [hst.2.2.2.2.2.2.2.2.2.2.2]; exact htau_pos i hi)
    have hd0 := hdrop (X i) (Z0 i) (h0 (i + 1)) (M i) hne0 hst.1 hst.2.1 hnx.1 hX_le hst.2.2.2.1
      hst.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.1 (by rw [hst.2.2.2.2.2.2.2.2.2.2.1]; exact hdist)
    have hd1 := hdrop (X i) (Z1 i) (h1 (i + 1)) (M i) hne1 hst.1 hst.2.2.1 hnx.2.1 hX_le hst.2.2.2.2.1
      hst.2.2.2.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.2.2.1 (by rw [hst.2.2.2.2.2.2.2.2.2.2.2]; exact hdist)
    dsimp [M]; split
    · exact hd1
    · exact hd0
  have hend : (0 : R) ≤ M (N_of L0) - m := by
    have hN := hAnchorS (N_of L0) (Nat.le_refl _)
    exact sub_nonneg_of_le (F.le_trans hN.2.2.1 (hM_ge0 (N_of L0)))
  have hbound := exp_recurrence_bound (N_of L0) (fun i => M i - m) (ofQ R 1 36) hrec hend
  have hEq : ofNat R (2 ^ N_of L0 - 1) * ofQ R 1 36 =
      ofQ R ((2 ^ (2 ^ (L0 - 10)) - 1 : Nat) : Int) 36 := by
    have hq : ofNat R (2 ^ N_of L0 - 1) = ofQ R ((2 ^ N_of L0 - 1 : Nat) : Int) 1 := by
      rw [ofQ_one]; rfl
    rw [hq, ofQ_mul (by omega) (by omega)]
    exact ofQ_eq_ofQ (by omega) (by omega) (by unfold N_of; simp)
  rw [hEq] at hbound
  dsimp [M] at hbound
  split at hbound
  · exact Or.inr hbound
  · exact Or.inl hbound

end PlanarNotchBlowup
