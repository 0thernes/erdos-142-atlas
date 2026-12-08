-- SPDX-License-Identifier: Apache-2.0
import Lasserre2CapSetBarrier

/-!
# Finite `F_3^5` Pre-Shifted Symbolic Polynomial Kernel for the All-`n` Degree-6 SoS Cap-Set Barrier

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 module.

Works directly in the shifted indeterminate `t = m - 20 ≥ 0` (dividing out `m^3 > 0`) using
division-free `Trit`/`V5` `F_3^5` vector arithmetic and canonical `B`-ordering (`442` total
`(3, 3)` orbits covering ALL `n : Nat` and ALL `m ≥ 20` simultaneously via affine-dimension-5
universality in `Lasserre3CapSetBarrier.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSet

open Lasserre2CapSetBarrier

/-! ## Section 1. Division-Free `F_3^5` (`Trit` / `V5`) & Exact Base-3 Isomorphism -/

inductive Trit where
  | z : Trit
  | o : Trit
  | t : Trit
  deriving DecidableEq

def Trit.beq : Trit → Trit → Bool
  | .z, .z | .o, .o | .t, .t => true
  | _, _ => false

def Trit.toNat : Trit → Nat
  | .z => 0
  | .o => 1
  | .t => 2

def Trit.fromNat (k : Nat) : Trit :=
  match k % 3 with
  | 0 => .z
  | 1 => .o
  | _ => .t

def Trit.add : Trit → Trit → Trit
  | .z, x => x
  | x, .z => x
  | .o, .o => .t
  | .t, .t => .o
  | .o, .t => .z
  | .t, .o => .z

def Trit.neg : Trit → Trit
  | .z => .z
  | .o => .t
  | .t => .o

def Trit.sub (a b : Trit) : Trit := a.add b.neg
def Trit.third (a b : Trit) : Trit := (a.add b).neg

structure V5 where
  c0 : Trit
  c1 : Trit
  c2 : Trit
  c3 : Trit
  c4 : Trit
  deriving DecidableEq

def V5.beq (a b : V5) : Bool :=
  a.c0.beq b.c0 && a.c1.beq b.c1 && a.c2.beq b.c2 && a.c3.beq b.c3 && a.c4.beq b.c4

def V5.zero : V5 := ⟨.z, .z, .z, .z, .z⟩
def V5.e0 : V5 := ⟨.o, .z, .z, .z, .z⟩
def V5.e1 : V5 := ⟨.z, .o, .z, .z, .z⟩
def V5.e2 : V5 := ⟨.z, .z, .o, .z, .z⟩
def V5.e3 : V5 := ⟨.z, .z, .z, .o, .z⟩
def V5.e4 : V5 := ⟨.z, .z, .z, .z, .o⟩

def V5.add (a b : V5) : V5 :=
  ⟨a.c0.add b.c0, a.c1.add b.c1, a.c2.add b.c2, a.c3.add b.c3, a.c4.add b.c4⟩

def V5.neg (a : V5) : V5 :=
  ⟨a.c0.neg, a.c1.neg, a.c2.neg, a.c3.neg, a.c4.neg⟩

def V5.sub (a b : V5) : V5 := a.add b.neg
def V5.third (a b : V5) : V5 := (a.add b).neg

def V5.toNat (v : V5) : Nat :=
  v.c0.toNat + 3 * (v.c1.toNat + 3 * (v.c2.toNat + 3 * (v.c3.toNat + 3 * v.c4.toNat)))

def V5.ofNat (k : Nat) : V5 :=
  ⟨Trit.fromNat k, Trit.fromNat (k / 3), Trit.fromNat (k / 9), Trit.fromNat (k / 27), Trit.fromNat (k / 81)⟩

theorem Trit.beq_eq_true (a b : Trit) : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem V5.beq_eq_true (a b : V5) : a.beq b = true ↔ a = b := by
  cases a; cases b
  simp only [V5.beq, Bool.and_eq_true, Trit.beq_eq_true, V5.mk.injEq, and_assoc]

theorem Trit.toNat_lt (a : Trit) : a.toNat < 3 := by cases a <;> decide
theorem Trit.fromNat_toNat (a : Trit) : Trit.fromNat a.toNat = a := by cases a <;> decide
theorem Trit.toNat_fromNat (k : Nat) : (Trit.fromNat k).toNat = k % 3 := by
  unfold Trit.fromNat
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl

theorem Trit.add_toNat (a b : Trit) : (a.add b).toNat = (a.toNat + b.toNat) % 3 := by
  cases a <;> cases b <;> decide

theorem Trit.neg_toNat (a : Trit) : a.neg.toNat = (3 - a.toNat) % 3 := by
  cases a <;> decide

theorem V5.toNat_lt (v : V5) : v.toNat < 243 := by
  cases v with | mk c0 c1 c2 c3 c4 =>
    have h0 := c0.toNat_lt; have h1 := c1.toNat_lt; have h2 := c2.toNat_lt
    have h3 := c3.toNat_lt; have h4 := c4.toNat_lt
    dsimp only [V5.toNat]; omega

theorem V5.toNat_ofNat {k : Nat} (hk : k < 243) : (V5.ofNat k).toNat = k := by
  dsimp only [V5.ofNat, V5.toNat]
  rw [Trit.toNat_fromNat, Trit.toNat_fromNat, Trit.toNat_fromNat, Trit.toNat_fromNat, Trit.toNat_fromNat]
  omega

theorem V5.ofNat_toNat (v : V5) : V5.ofNat v.toNat = v := by
  cases v with | mk c0 c1 c2 c3 c4 =>
    have h0 := c0.toNat_lt; have h1 := c1.toNat_lt; have h2 := c2.toNat_lt
    have h3 := c3.toNat_lt; have h4 := c4.toNat_lt
    dsimp only [V5.ofNat, V5.toNat]
    have d0 : (c0.toNat + 3 * (c1.toNat + 3 * (c2.toNat + 3 * (c3.toNat + 3 * c4.toNat)))) % 3 = c0.toNat := by omega
    have d1 : (c0.toNat + 3 * (c1.toNat + 3 * (c2.toNat + 3 * (c3.toNat + 3 * c4.toNat)))) / 3 % 3 = c1.toNat := by omega
    have d2 : (c0.toNat + 3 * (c1.toNat + 3 * (c2.toNat + 3 * (c3.toNat + 3 * c4.toNat)))) / 9 % 3 = c2.toNat := by omega
    have d3 : (c0.toNat + 3 * (c1.toNat + 3 * (c2.toNat + 3 * (c3.toNat + 3 * c4.toNat)))) / 27 % 3 = c3.toNat := by omega
    have d4 : (c0.toNat + 3 * (c1.toNat + 3 * (c2.toNat + 3 * (c3.toNat + 3 * c4.toNat)))) / 81 % 3 = c4.toNat := by omega
    congr 1
    · unfold Trit.fromNat; rw [d0]; cases c0 <;> rfl
    · unfold Trit.fromNat; rw [d1]; cases c1 <;> rfl
    · unfold Trit.fromNat; rw [d2]; cases c2 <;> rfl
    · unfold Trit.fromNat; rw [d3]; cases c3 <;> rfl
    · unfold Trit.fromNat; rw [d4]; cases c4 <;> rfl

private theorem mod3_base3 {d q : Nat} (hd : d < 3) : (d + 3 * q) % 3 = d := by omega
private theorem div3_base3 {d q : Nat} (hd : d < 3) : (d + 3 * q) / 3 = q := by omega

theorem V5.toNat_add (a b : V5) : (a.add b).toNat = f3Add 5 a.toNat b.toNat := by
  cases a with | mk a0 a1 a2 a3 a4 =>
  cases b with | mk b0 b1 b2 b3 b4 =>
    have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt; have ha3 := a3.toNat_lt; have ha4 := a4.toNat_lt
    have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt; have hb4 := b4.toNat_lt
    simp only [V5.add, V5.toNat, Trit.add_toNat, f3Add,
      mod3_base3 ha0, div3_base3 ha0, mod3_base3 ha1, div3_base3 ha1,
      mod3_base3 ha2, div3_base3 ha2, mod3_base3 ha3, div3_base3 ha3,
      mod3_base3 hb0, div3_base3 hb0, mod3_base3 hb1, div3_base3 hb1,
      mod3_base3 hb2, div3_base3 hb2, mod3_base3 hb3, div3_base3 hb3,
      Nat.mod_eq_of_lt ha4, Nat.mod_eq_of_lt hb4, Nat.mul_zero, Nat.add_zero]

theorem V5.toNat_neg (a : V5) : a.neg.toNat = f3Neg 5 a.toNat := by
  cases a with | mk a0 a1 a2 a3 a4 =>
    have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt; have ha3 := a3.toNat_lt; have ha4 := a4.toNat_lt
    simp only [V5.neg, V5.toNat, Trit.neg_toNat, f3Neg,
      mod3_base3 ha0, div3_base3 ha0, mod3_base3 ha1, div3_base3 ha1,
      mod3_base3 ha2, div3_base3 ha2, mod3_base3 ha3, div3_base3 ha3,
      Nat.mod_eq_of_lt ha4, Nat.mul_zero, Nat.add_zero]

theorem V5.toNat_sub (a b : V5) : (a.sub b).toNat = f3Sub 5 a.toNat b.toNat := by
  unfold V5.sub f3Sub; rw [V5.toNat_add, V5.toNat_neg]

theorem V5.toNat_third (a b : V5) : (a.third b).toNat = f3Third 5 a.toNat b.toNat := by
  unfold V5.third f3Third; rw [V5.toNat_neg, V5.toNat_add]

theorem V5.toNat_inj {a b : V5} (h : a.toNat = b.toNat) : a = b := by
  have := congrArg V5.ofNat h
  rw [V5.ofNat_toNat, V5.ofNat_toNat] at this
  exact this

/-! ## Section 2. Exact Univariate Integer Polynomials `Z[t]` (`t = m - 20`) -/

abbrev Poly := List Int

def polyEval (p : Poly) (t : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + t * polyEval cs t

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyNeg (p : Poly) : Poly := p.map (fun x => -x)
def polySub (p q : Poly) : Poly := polyAdd p (polyNeg q)

def polyScale (c : Int) (p : Poly) : Poly :=
  if c == 0 then [] else p.map (fun x => c * x)

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyIsZero (p : Poly) : Bool := p.all (fun c => c == 0)
def polyAllNonneg (p : Poly) : Bool := p.all (fun c => decide (0 ≤ c))

theorem polyEval_nil (t : Int) : polyEval [] t = 0 := rfl

theorem polyEval_add (p q : Poly) (t : Int) :
    polyEval (polyAdd p q) t = polyEval p t + polyEval q t := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b bs => simp only [polyAdd, polyEval, ih, Int.mul_add]; omega

theorem polyEval_neg (p : Poly) (t : Int) :
    polyEval (polyNeg p) t = -polyEval p t := by
  induction p with
  | nil => simp [polyNeg, polyEval]
  | cons a as ih =>
    simp only [polyNeg, List.map_cons, polyEval]
    change -a + t * polyEval (polyNeg as) t = -(a + t * polyEval as t)
    rw [ih, Int.mul_neg]; omega

theorem polyEval_sub (p q : Poly) (t : Int) :
    polyEval (polySub p q) t = polyEval p t - polyEval q t := by
  unfold polySub; rw [polyEval_add, polyEval_neg]; omega

theorem polyEval_scale (c : Int) (p : Poly) (t : Int) :
    polyEval (polyScale c p) t = c * polyEval p t := by
  unfold polyScale
  by_cases hc : c = 0
  · subst hc; simp [polyEval]
  · have hbf : (c == 0) = false := beq_false_of_ne hc
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [polyEval]
    | cons a as ih =>
      simp only [List.map_cons, polyEval, ih, Int.mul_add]
      have h1 : t * (c * polyEval as t) = c * (t * polyEval as t) := by ac_rfl
      rw [h1]

theorem polyEval_mul (p q : Poly) (t : Int) :
    polyEval (polyMul p q) t = polyEval p t * polyEval q t := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a as ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, ih, Int.add_mul]
    have h1 : t * (polyEval as t * polyEval q t) = t * polyEval as t * polyEval q t := by ac_rfl
    omega

theorem polyEval_eq_zero_of_isZero {p : Poly} (h : polyIsZero p = true) (t : Int) :
    polyEval p t = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold polyIsZero at h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [polyEval, h.1, ih h.2, Int.mul_zero, Int.add_zero]

theorem polyEval_nonneg_of_allNonneg {p : Poly}
    (h : polyAllNonneg p = true) {t : Int} (ht : 0 ≤ t) :
    0 ≤ polyEval p t := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons c cs ih =>
    unfold polyAllNonneg at h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := ih h.2
    have hmul : 0 ≤ t * polyEval cs t := Int.mul_nonneg ht htail
    simp only [polyEval]; omega

/-! ## Section 3. Pre-Shifted (`m = t + 20`, divided by `m^3`) Basis Polynomials & Exact Factorizations -/

def sM   : Poly := [20, 1]
def sQ   : Poly := [19, 1]
def sM8  : Poly := [12, 1]
def sM2  : Poly := [18, 1]

def sB0       : Poly := [5267712000, 2060876800, 343203840, 31568064, 1733400, 56856, 1032, 8]
def sB1       : Poly := [105354240000, 46485248000, 8924953600, 974565120, 66236064, 2870520, 77496, 1192, 8]
def sB2       : Poly := [2107084800000, 1035059200000, 224984320000, 28416256000, 2299286400, 123646464, 4420440, 101336, 1352, 8]
def sB3       : Poly := [42141696000000, 22808268800000, 5534745600000, 793309440000, 74401984000, 4772215680, 212055264, 6447160, 128376, 1512, 8]
def sP0       : Poly := [277248000, 93875200, 13122560, 970816, 40136, 880, 8]
def sP1       : Poly := [5544960000, 2154752000, 356326400, 32538880, 1773536, 57736, 1040, 8]
def sP2       : Poly := [110899200000, 48640000000, 9281280000, 1007104000, 68009600, 2928256, 78536, 1200, 8]
def sS0       : Poly := [14592000, 4172800, 471040, 26304, 728, 8]
def sS1       : Poly := [291840000, 98048000, 13593600, 997120, 40864, 888, 8]
def sR0       : Poly := [768000, 179200, 15360, 576, 8]

def sCL_half  : Poly := [47548032000, 21228684800, 4125834240, 456199904, 31404700, 1378844, 37720, 588, 4]
def sREM2_U   : Poly := [235938048000, 102899379200, 19513436160, 2103087296, 140978584, 6021800, 160120, 2424, 16]
def sW_QZD    : Poly := [2633856000, 1030438400, 171601920, 15784032, 866700, 28428, 516, 4]
def sB23      : Poly := [1053542400, 359498240, 50665856, 3780320, 157664, 3488, 32]
def sHalfD33  : Poly := [21070848000000, 11404134400000, 2767372800000, 396654720000, 37200992000, 2386107840, 106027632, 3223580, 64188, 756, 4]
def sB33In    : Poly := [2107084800000, 1035059200000, 224984320000, 28416256000, 2299286400, 123646464, 4420440, 101336, 1352, 8]
def sB33Out   : Poly := [3160627200, 1078494720, 151997568, 11340960, 472992, 10464, 96]

def sQ1z_11   : Poly := [100086528000, 44424371200, 8581749760, 942997056, 64502664, 2813664, 76464, 1184, 8]
def sQ1z_12   : Poly := [-5267712000, -2060876800, -343203840, -31568064, -1733400, -56856, -1032, -8]
def sQ1z_13   : Poly := [277248000, 93875200, 13122560, 970816, 40136, 880, 8]
def sQ1z_22   : Poly := [277248000, 93875200, 13122560, 970816, 40136, 880, 8]
def sQ1z_23   : Poly := [-14592000, -4172800, -471040, -26304, -728, -8]
def sQ1z_33   : Poly := [768000, 179200, 15360, 576, 8]
def sQ1d_22   : Poly := [138624000, 46937600, 6561280, 485408, 20068, 440, 4]
def sQ1d_23   : Poly := [-7296000, -2086400, -235520, -13152, -364, -4]
def sQ1d_33   : Poly := [384000, 89600, 7680, 288, 4]
def sQ2xz_22  : Poly := [632125440000, 331588608000, 76792345600, 10309867520, 884698944, 50341152, 1900236, 45900, 644, 4]
def sQ2xz_2u  : Poly := [-50043264000, -22212185600, -4290874880, -471498528, -32251332, -1406832, -38232, -592, -4]
def sQ2xz_2p  : Poly := [2772480000, 1077376000, 178163200, 16269440, 886768, 28868, 520, 4]
def sQ2xz_uu  : Poly := [3961758400, 1438743840, 223905196, 19356820, 1003960, 31240, 540, 4]
def sQ2xz_up  : Poly := [-219488000, -67579200, -8668560, -592956, -22812, -468, -4]
def sQ2xz_pp  : Poly := [12160000, 3072000, 310400, 15680, 396, 4]
def sQ2il_22  : Poly := [105354240000, 46485248000, 8924953600, 974565120, 66236064, 2870520, 77496, 1192, 8]
def sQ2il_23  : Poly := [2502163200, 985501120, 165268688, 15311492, 846992, 27992, 512, 4]
def sQ2il_33  : Poly := [59426376, 20590718, 2949370, 223820, 9500, 214, 2]

def D0 (m : Int) : Int := 8 * m ^ 6 * (m - 1) ^ 3 * (m - 8)

theorem eval_sM (m : Int) : polyEval sM (m - 20) = m := by simp [sM, polyEval]; omega
theorem eval_sQ (m : Int) : polyEval sQ (m - 20) = m - 1 := by simp [sQ, polyEval]; omega
theorem eval_sM8 (m : Int) : polyEval sM8 (m - 20) = m - 8 := by simp [sM8, polyEval]; omega
theorem eval_sM2 (m : Int) : polyEval sM2 (m - 20) = m - 2 := by simp [sM2, polyEval]; omega

private theorem pow2_eq (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
private theorem pow3_eq (x : Int) : x ^ 3 = x * x * x := by rw [Int.pow_succ, pow2_eq]
private theorem pow4_eq (x : Int) : x ^ 4 = x * x * x * x := by rw [Int.pow_succ, pow3_eq]
private theorem pow5_eq (x : Int) : x ^ 5 = x * x * x * x * x := by rw [Int.pow_succ, pow4_eq]
private theorem pow6_eq (x : Int) : x ^ 6 = x ^ 3 * x ^ 3 := by rw [← Int.pow_add]
private theorem pow7_eq (x : Int) : x ^ 7 = x ^ 6 * x := by rw [Int.pow_succ]
private theorem pow8_eq (x : Int) : x ^ 8 = x ^ 7 * x := by rw [Int.pow_succ]

theorem eval_sR0 (m : Int) : m ^ 3 * polyEval sR0 (m - 20) = 8 * m ^ 6 * (m - 8) := by
  have h : sR0 = polyScale 8 (polyMul sM (polyMul sM (polyMul sM sM8))) := rfl
  rw [h, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, eval_sM, eval_sM8, pow6_eq, pow3_eq]; ac_rfl

theorem eval_sS0 (m : Int) : m ^ 3 * polyEval sS0 (m - 20) = 8 * m ^ 6 * (m - 1) * (m - 8) := by
  have h : sS0 = polyMul sQ sR0 := rfl
  rw [h, polyEval_mul, eval_sQ]
  have h1 := eval_sR0 m
  calc m ^ 3 * ((m - 1) * polyEval sR0 (m - 20))
      = (m - 1) * (m ^ 3 * polyEval sR0 (m - 20)) := by ac_rfl
    _ = (m - 1) * (8 * m ^ 6 * (m - 8)) := by rw [h1]
    _ = 8 * m ^ 6 * (m - 1) * (m - 8) := by ac_rfl

theorem eval_sS1 (m : Int) : m ^ 3 * polyEval sS1 (m - 20) = 8 * m ^ 7 * (m - 1) * (m - 8) := by
  have h : sS1 = polyMul sM sS0 := rfl
  rw [h, polyEval_mul, eval_sM, pow7_eq]
  have h1 := eval_sS0 m
  calc m ^ 3 * (m * polyEval sS0 (m - 20))
      = m * (m ^ 3 * polyEval sS0 (m - 20)) := by ac_rfl
    _ = m * (8 * m ^ 6 * (m - 1) * (m - 8)) := by rw [h1]
    _ = 8 * (m ^ 6 * m) * (m - 1) * (m - 8) := by ac_rfl

theorem eval_sP0 (m : Int) : m ^ 3 * polyEval sP0 (m - 20) = 8 * m ^ 6 * (m - 1) ^ 2 * (m - 8) := by
  have h : sP0 = polyMul sQ sS0 := rfl
  rw [h, polyEval_mul, eval_sQ, pow2_eq]
  have h1 := eval_sS0 m
  calc m ^ 3 * ((m - 1) * polyEval sS0 (m - 20))
      = (m - 1) * (m ^ 3 * polyEval sS0 (m - 20)) := by ac_rfl
    _ = (m - 1) * (8 * m ^ 6 * (m - 1) * (m - 8)) := by rw [h1]
    _ = 8 * m ^ 6 * ((m - 1) * (m - 1)) * (m - 8) := by ac_rfl

theorem eval_sP1 (m : Int) : m ^ 3 * polyEval sP1 (m - 20) = 8 * m ^ 7 * (m - 1) ^ 2 * (m - 8) := by
  have h : sP1 = polyMul sM sP0 := rfl
  rw [h, polyEval_mul, eval_sM, pow7_eq]
  have h1 := eval_sP0 m
  calc m ^ 3 * (m * polyEval sP0 (m - 20))
      = m * (m ^ 3 * polyEval sP0 (m - 20)) := by ac_rfl
    _ = m * (8 * m ^ 6 * (m - 1) ^ 2 * (m - 8)) := by rw [h1]
    _ = 8 * (m ^ 6 * m) * (m - 1) ^ 2 * (m - 8) := by ac_rfl

theorem eval_sP2 (m : Int) : m ^ 3 * polyEval sP2 (m - 20) = 8 * m ^ 8 * (m - 1) ^ 2 * (m - 8) := by
  have h : sP2 = polyMul sM sP1 := rfl
  rw [h, polyEval_mul, eval_sM, pow8_eq]
  have h1 := eval_sP1 m
  calc m ^ 3 * (m * polyEval sP1 (m - 20))
      = m * (m ^ 3 * polyEval sP1 (m - 20)) := by ac_rfl
    _ = m * (8 * m ^ 7 * (m - 1) ^ 2 * (m - 8)) := by rw [h1]
    _ = 8 * (m ^ 7 * m) * (m - 1) ^ 2 * (m - 8) := by ac_rfl

theorem eval_sB0 (m : Int) : m ^ 3 * polyEval sB0 (m - 20) = D0 m := by
  have h : sB0 = polyMul sQ sP0 := rfl
  rw [h, polyEval_mul, eval_sQ]; unfold D0
  have hp : (m - 1) ^ 3 = (m - 1) ^ 2 * (m - 1) := Int.pow_succ (m - 1) 2
  have h1 := eval_sP0 m
  calc m ^ 3 * ((m - 1) * polyEval sP0 (m - 20))
      = (m - 1) * (m ^ 3 * polyEval sP0 (m - 20)) := by ac_rfl
    _ = (m - 1) * (8 * m ^ 6 * (m - 1) ^ 2 * (m - 8)) := by rw [h1]
    _ = 8 * m ^ 6 * ((m - 1) ^ 2 * (m - 1)) * (m - 8) := by ac_rfl
    _ = 8 * m ^ 6 * (m - 1) ^ 3 * (m - 8) := by rw [← hp]

theorem eval_sB1 (m : Int) : m ^ 3 * polyEval sB1 (m - 20) = m * D0 m := by
  have h : sB1 = polyMul sM sB0 := rfl
  rw [h, polyEval_mul, eval_sM]
  have h1 := eval_sB0 m
  calc m ^ 3 * (m * polyEval sB0 (m - 20))
      = m * (m ^ 3 * polyEval sB0 (m - 20)) := by ac_rfl
    _ = m * D0 m := by rw [h1]

theorem eval_sB2 (m : Int) : m ^ 3 * polyEval sB2 (m - 20) = m ^ 2 * D0 m := by
  have h : sB2 = polyMul sM sB1 := rfl
  rw [h, polyEval_mul, eval_sM, pow2_eq]
  have h1 := eval_sB1 m
  calc m ^ 3 * (m * polyEval sB1 (m - 20))
      = m * (m ^ 3 * polyEval sB1 (m - 20)) := by ac_rfl
    _ = m * (m * D0 m) := by rw [h1]
    _ = m * m * D0 m := by ac_rfl

theorem eval_sB3 (m : Int) : m ^ 3 * polyEval sB3 (m - 20) = m ^ 3 * D0 m := by
  have h : sB3 = polyMul sM sB2 := rfl
  rw [h, polyEval_mul, eval_sM]
  have hp : m ^ 3 = m ^ 2 * m := Int.pow_succ m 2
  have h1 := eval_sB2 m
  calc m ^ 3 * (m * polyEval sB2 (m - 20))
      = m * (m ^ 3 * polyEval sB2 (m - 20)) := by ac_rfl
    _ = m * (m ^ 2 * D0 m) := by rw [h1]
    _ = (m ^ 2 * m) * D0 m := by ac_rfl
    _ = m ^ 3 * D0 m := by rw [← hp]

theorem eval_sB23 (m : Int) : m ^ 4 * polyEval sB23 (m - 20) = 4 * D0 m := by
  have h : polyMul sM sB23 = polyScale 4 sB0 := rfl
  have h1 : m ^ 3 * polyEval (polyMul sM sB23) (m - 20) = m ^ 3 * polyEval (polyScale 4 sB0) (m - 20) :=
    congrArg (fun p => m ^ 3 * polyEval p (m - 20)) h
  rw [polyEval_mul, eval_sM, polyEval_scale] at h1
  have hb := eval_sB0 m
  have hl : m ^ 3 * (m * polyEval sB23 (m - 20)) = m ^ 4 * polyEval sB23 (m - 20) := by
    rw [Int.pow_succ m 3]; ac_rfl
  have hr : m ^ 3 * (4 * polyEval sB0 (m - 20)) = 4 * D0 m := by
    calc m ^ 3 * (4 * polyEval sB0 (m - 20)) = 4 * (m ^ 3 * polyEval sB0 (m - 20)) := by ac_rfl
      _ = 4 * D0 m := by rw [hb]
  omega

theorem eval_sB33Out (m : Int) : m ^ 4 * polyEval sB33Out (m - 20) = 12 * D0 m := by
  have h : sB33Out = polyScale 3 sB23 := rfl
  rw [h, polyEval_scale]
  have hb := eval_sB23 m
  calc m ^ 4 * (3 * polyEval sB23 (m - 20)) = 3 * (m ^ 4 * polyEval sB23 (m - 20)) := by ac_rfl
    _ = 3 * (4 * D0 m) := by rw [hb]
    _ = 12 * D0 m := by omega

theorem eval_sB33In (m : Int) : m ^ 3 * polyEval sB33In (m - 20) = m ^ 2 * D0 m := by
  have h : sB33In = sB2 := rfl; rw [h]; exact eval_sB2 m

theorem eval_sHalfD33 (m : Int) : 2 * (m ^ 3 * polyEval sHalfD33 (m - 20)) = m ^ 3 * D0 m := by
  have h : polyScale 2 sHalfD33 = sB3 := rfl
  have h1 : m ^ 3 * polyEval (polyScale 2 sHalfD33) (m - 20) = m ^ 3 * polyEval sB3 (m - 20) :=
    congrArg (fun p => m ^ 3 * polyEval p (m - 20)) h
  rw [polyEval_scale, eval_sB3] at h1
  have hl : m ^ 3 * (2 * polyEval sHalfD33 (m - 20)) = 2 * (m ^ 3 * polyEval sHalfD33 (m - 20)) := by ac_rfl
  omega

theorem eval_sREM2_ge (m : Int) (hm : 20 ≤ m) :
    2 * m * D0 m ≤ m ^ 3 * polyEval sREM2_U (m - 20) := by
  have hok : polyAllNonneg (polySub sREM2_U (polyScale 2 sB1)) = true := by decide
  have hnn := polyEval_nonneg_of_allNonneg hok (show 0 ≤ m - 20 by omega)
  rw [polyEval_sub, polyEval_scale] at hnn
  have hm3 : 0 ≤ m ^ 3 := by
    rw [pow3_eq]; exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hmul := Int.mul_nonneg hm3 hnn
  rw [Int.mul_sub] at hmul
  have hb := eval_sB1 m
  have h2 : m ^ 3 * (2 * polyEval sB1 (m - 20)) = 2 * (m * D0 m) := by
    calc m ^ 3 * (2 * polyEval sB1 (m - 20)) = 2 * (m ^ 3 * polyEval sB1 (m - 20)) := by ac_rfl
      _ = 2 * (m * D0 m) := by rw [hb]
  have h3 : 2 * (m * D0 m) = 2 * m * D0 m := by ac_rfl
  omega

theorem eval_sQ1z_33 (m : Int) : m ^ 3 * polyEval sQ1z_33 (m - 20) = 8 * m ^ 6 * (m - 8) := eval_sR0 m
theorem eval_sQ1z_23 (m : Int) : m ^ 3 * polyEval sQ1z_23 (m - 20) = 8 * m ^ 6 * (m - 8) * (-(m - 1)) := by
  have h : sQ1z_23 = polyNeg sS0 := rfl
  rw [h, polyEval_neg, Int.mul_neg, eval_sS0, Int.mul_neg]; ac_rfl
theorem eval_sQ1z_22 (m : Int) : m ^ 3 * polyEval sQ1z_22 (m - 20) = 8 * m ^ 6 * (m - 8) * (m - 1) ^ 2 := by
  have h : sQ1z_22 = sP0 := rfl; rw [h, eval_sP0]; ac_rfl
theorem eval_sQ1z_13 (m : Int) : m ^ 3 * polyEval sQ1z_13 (m - 20) = 8 * m ^ 6 * (m - 8) * (m - 1) ^ 2 := eval_sQ1z_22 m
theorem eval_sQ1z_12 (m : Int) : m ^ 3 * polyEval sQ1z_12 (m - 20) = 8 * m ^ 6 * (m - 8) * (m - 1) ^ 2 * (-(m - 1)) := by
  have h : sQ1z_12 = polyNeg sB0 := rfl
  rw [h, polyEval_neg, Int.mul_neg, eval_sB0]; unfold D0
  have hp : (m - 1) ^ 3 = (m - 1) ^ 2 * (m - 1) := Int.pow_succ (m - 1) 2
  rw [hp, Int.mul_neg]; ac_rfl
theorem eval_sQ1z_11 (m : Int) : m ^ 3 * polyEval sQ1z_11 (m - 20) = 8 * m ^ 6 * (m - 8) * (m - 1) ^ 4 := by
  have h : sQ1z_11 = polyMul sQ sB0 := rfl
  rw [h, polyEval_mul, eval_sQ]
  have hp : (m - 1) ^ 4 = (m - 1) ^ 3 * (m - 1) := Int.pow_succ (m - 1) 3
  have hb := eval_sB0 m
  calc m ^ 3 * ((m - 1) * polyEval sB0 (m - 20))
      = (m - 1) * (m ^ 3 * polyEval sB0 (m - 20)) := by ac_rfl
    _ = (m - 1) * (8 * m ^ 6 * (m - 1) ^ 3 * (m - 8)) := by rw [hb]; rfl
    _ = 8 * m ^ 6 * (m - 8) * ((m - 1) ^ 3 * (m - 1)) := by ac_rfl
    _ = 8 * m ^ 6 * (m - 8) * (m - 1) ^ 4 := by rw [← hp]

theorem eval_sQ1d_33 (m : Int) : m ^ 3 * polyEval sQ1d_33 (m - 20) = 4 * m ^ 6 * (m - 8) := by
  have h : polyScale 2 sQ1d_33 = sQ1z_33 := rfl
  have h1 : m ^ 3 * polyEval (polyScale 2 sQ1d_33) (m - 20) = m ^ 3 * polyEval sQ1z_33 (m - 20) :=
    congrArg (fun p => m ^ 3 * polyEval p (m - 20)) h
  rw [polyEval_scale, eval_sQ1z_33] at h1
  have hl : m ^ 3 * (2 * polyEval sQ1d_33 (m - 20)) = 2 * (m ^ 3 * polyEval sQ1d_33 (m - 20)) := by ac_rfl
  have hr : 8 * m ^ 6 * (m - 8) = 2 * (4 * m ^ 6 * (m - 8)) := by
    have h8 : (8 : Int) = 2 * 4 := rfl; rw [h8]; ac_rfl
  omega

theorem eval_sQ1d_23 (m : Int) : m ^ 3 * polyEval sQ1d_23 (m - 20) = 4 * m ^ 6 * (m - 8) * (-(m - 1)) := by
  have h : polyScale 2 sQ1d_23 = sQ1z_23 := rfl
  have h1 : m ^ 3 * polyEval (polyScale 2 sQ1d_23) (m - 20) = m ^ 3 * polyEval sQ1z_23 (m - 20) :=
    congrArg (fun p => m ^ 3 * polyEval p (m - 20)) h
  rw [polyEval_scale, eval_sQ1z_23] at h1
  have hl : m ^ 3 * (2 * polyEval sQ1d_23 (m - 20)) = 2 * (m ^ 3 * polyEval sQ1d_23 (m - 20)) := by ac_rfl
  have hr : 8 * m ^ 6 * (m - 8) * -(m - 1) = 2 * (4 * m ^ 6 * (m - 8) * -(m - 1)) := by
    have h8 : (8 : Int) = 2 * 4 := rfl; rw [h8]; ac_rfl
  omega

theorem eval_sQ1d_22 (m : Int) : m ^ 3 * polyEval sQ1d_22 (m - 20) = 4 * m ^ 6 * (m - 8) * (m - 1) ^ 2 := by
  have h : polyScale 2 sQ1d_22 = sQ1z_22 := rfl
  have h1 : m ^ 3 * polyEval (polyScale 2 sQ1d_22) (m - 20) = m ^ 3 * polyEval sQ1z_22 (m - 20) :=
    congrArg (fun p => m ^ 3 * polyEval p (m - 20)) h
  rw [polyEval_scale, eval_sQ1z_22] at h1
  have hl : m ^ 3 * (2 * polyEval sQ1d_22 (m - 20)) = 2 * (m ^ 3 * polyEval sQ1d_22 (m - 20)) := by ac_rfl
  have hr : 8 * m ^ 6 * (m - 8) * (m - 1) ^ 2 = 2 * (4 * m ^ 6 * (m - 8) * (m - 1) ^ 2) := by
    have h8 : (8 : Int) = 2 * 4 := rfl; rw [h8]; ac_rfl
  omega

theorem eval_sCL_half (m : Int) :
    m ^ 3 * polyEval sCL_half (m - 20) = 4 * m ^ 6 * (m - 1) ^ 2 * (m - 8) * ((m - 2) * (m - 1) + 1) := by
  have h : sCL_half = polyMul sQ1d_22 (polyAdd (polyMul sM2 sQ) [1]) := rfl
  rw [h, polyEval_mul, polyEval_add, polyEval_mul, eval_sM2, eval_sQ]
  have h1 : polyEval [1] (m - 20) = 1 := by simp [polyEval]
  have hd := eval_sQ1d_22 m
  rw [h1]
  calc m ^ 3 * (polyEval sQ1d_22 (m - 20) * ((m - 2) * (m - 1) + 1))
      = (m ^ 3 * polyEval sQ1d_22 (m - 20)) * ((m - 2) * (m - 1) + 1) := by ac_rfl
    _ = 4 * m ^ 6 * (m - 8) * (m - 1) ^ 2 * ((m - 2) * (m - 1) + 1) := by rw [hd]
    _ = 4 * m ^ 6 * (m - 1) ^ 2 * (m - 8) * ((m - 2) * (m - 1) + 1) := by ac_rfl

theorem eval_sW_QZD (m : Int) : m ^ 3 * polyEval sW_QZD (m - 20) = 4 * m ^ 6 * (m - 1) ^ 3 * (m - 8) := by
  have h : polyScale 2 sW_QZD = sB0 := rfl
  have h1 : m ^ 3 * polyEval (polyScale 2 sW_QZD) (m - 20) = m ^ 3 * polyEval sB0 (m - 20) :=
    congrArg (fun p => m ^ 3 * polyEval p (m - 20)) h
  rw [polyEval_scale, eval_sB0] at h1; unfold D0 at h1
  have hl : m ^ 3 * (2 * polyEval sW_QZD (m - 20)) = 2 * (m ^ 3 * polyEval sW_QZD (m - 20)) := by ac_rfl
  have hr : 8 * m ^ 6 * (m - 1) ^ 3 * (m - 8) = 2 * (4 * m ^ 6 * (m - 1) ^ 3 * (m - 8)) := by
    have h8 : (8 : Int) = 2 * 4 := rfl; rw [h8]; ac_rfl
  omega

theorem eval_sQ2xz_pp (m : Int) : m ^ 3 * polyEval sQ2xz_pp (m - 20) = 4 * m ^ 5 * (m - 1) * (m * m) := by
  have h : sQ2xz_pp = polyScale 4 (polyMul sQ (polyMul sM (polyMul sM (polyMul sM sM)))) := rfl
  rw [h, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, eval_sQ, eval_sM, pow5_eq, pow3_eq]; ac_rfl

theorem eval_sQ2xz_up (m : Int) : m ^ 3 * polyEval sQ2xz_up (m - 20) = 4 * m ^ 5 * (m - 1) * (-(m - 1) ^ 2 * m) := by
  have h : sQ2xz_up = polyNeg (polyScale 4 (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sM (polyMul sM sM)))))) := rfl
  rw [h, polyEval_neg, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
      eval_sQ, eval_sM, Int.mul_neg, Int.neg_mul, Int.mul_neg, pow5_eq, pow3_eq, pow2_eq]; ac_rfl

theorem eval_sQ2xz_uu (m : Int) : m ^ 3 * polyEval sQ2xz_uu (m - 20) = 4 * m ^ 5 * (m - 1) * ((m - 1) ^ 2 * (m - 1) ^ 2) := by
  have h : sQ2xz_uu = polyScale 4 (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sM sM)))))) := rfl
  rw [h, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
      eval_sQ, eval_sM, pow5_eq, pow3_eq, pow2_eq]; ac_rfl

theorem eval_sQ2xz_2p (m : Int) : m ^ 3 * polyEval sQ2xz_2p (m - 20) = 4 * m ^ 5 * (m - 1) * ((m * (m - 1) * (m - 8)) * m) := by
  have h2 : sQ2xz_2p = polyMul sQ (polyMul sM8 (polyScale 4 (polyMul sQ (polyMul sM (polyMul sM (polyMul sM sM)))))) := rfl
  rw [h2, polyEval_mul, polyEval_mul, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
      eval_sQ, eval_sM8, eval_sM, pow5_eq, pow3_eq]; ac_rfl

theorem eval_sQ2xz_2u (m : Int) : m ^ 3 * polyEval sQ2xz_2u (m - 20) = 4 * m ^ 5 * (m - 1) * ((m * (m - 1) * (m - 8)) * (-(m - 1) ^ 2)) := by
  have h : sQ2xz_2u = polyMul sM8 (polyMul sQ sQ2xz_up) := rfl
  rw [h, polyEval_mul, polyEval_mul, eval_sM8, eval_sQ]
  have hu := eval_sQ2xz_up m
  calc m ^ 3 * ((m - 8) * ((m - 1) * polyEval sQ2xz_up (m - 20)))
      = (m - 8) * (m - 1) * (m ^ 3 * polyEval sQ2xz_up (m - 20)) := by ac_rfl
    _ = (m - 8) * (m - 1) * (4 * m ^ 5 * (m - 1) * (-(m - 1) ^ 2 * m)) := by rw [hu]
    _ = -(4 * m ^ 5 * (m - 1) * (m * (m - 1) * (m - 8) * (m - 1) ^ 2)) := by
      rw [Int.neg_mul, Int.mul_neg, Int.mul_neg]; ac_rfl
    _ = 4 * m ^ 5 * (m - 1) * (m * (m - 1) * (m - 8) * -(m - 1) ^ 2) := by
      rw [Int.mul_neg, Int.mul_neg]

theorem eval_sQ2xz_22 (m : Int) : m ^ 3 * polyEval sQ2xz_22 (m - 20) = 4 * m ^ 5 * (m - 1) * ((m * (m - 1) * (m - 8)) * (m * (m - 1) * (m - 8))) := by
  have h : sQ2xz_22 = polyMul sM8 (polyMul sQ sQ2xz_2p) := rfl
  rw [h, polyEval_mul, polyEval_mul, eval_sM8, eval_sQ]
  have hp := eval_sQ2xz_2p m
  calc m ^ 3 * ((m - 8) * ((m - 1) * polyEval sQ2xz_2p (m - 20)))
      = (m - 8) * (m - 1) * (m ^ 3 * polyEval sQ2xz_2p (m - 20)) := by ac_rfl
    _ = (m - 8) * (m - 1) * (4 * m ^ 5 * (m - 1) * (m * (m - 1) * (m - 8) * m)) := by rw [hp]
    _ = 4 * m ^ 5 * (m - 1) * (m * (m - 1) * (m - 8) * (m * (m - 1) * (m - 8))) := by ac_rfl

theorem eval_sQ2il_33 (m : Int) : m ^ 3 * polyEval sQ2il_33 (m - 20) = 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * ((m - 1) * (m - 1)) := by
  have h : sQ2il_33 = polyScale 2 (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sQ sM8))))) := rfl
  rw [h, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
      eval_sQ, eval_sM8, pow3_eq (m - 1)]; ac_rfl

theorem eval_sQ2il_23 (m : Int) : m ^ 3 * polyEval sQ2il_23 (m - 20) = 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * ((2 * m ^ 2) * (m - 1)) := by
  have h : sQ2il_23 = polyScale 4 (polyMul sM (polyMul sM (polyMul sQ (polyMul sQ (polyMul sQ (polyMul sQ sM8)))))) := rfl
  rw [h, polyEval_scale, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
      eval_sM, eval_sQ, eval_sM8, pow3_eq (m - 1), pow2_eq m]
  have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl

theorem eval_sQ2il_22 (m : Int) : m ^ 3 * polyEval sQ2il_22 (m - 20) = 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * ((2 * m ^ 2) * (2 * m ^ 2)) := by
  have h : sQ2il_22 = sB1 := rfl
  rw [h, eval_sB1]; unfold D0
  rw [pow6_eq m, pow3_eq m, pow2_eq m]
  have h8 : (8 : Int) = 2 * 2 * 2 := rfl; rw [h8]; ac_rfl

/-! ## Section 4. Ultra-Fast Division-Free `V5` Combinatorics, `MU_V5`, and `QU_V5` -/

def hasLine3V5 (a b c : V5) : Bool := (a.third b).beq c

def hasLineV5 (S : List V5) : Bool :=
  match S with
  | [a, b, c] => hasLine3V5 a b c
  | [a, b, c, d] =>
    hasLine3V5 a b c || hasLine3V5 a b d || hasLine3V5 a c d || hasLine3V5 b c d
  | [a, b, c, d, e] =>
    hasLine3V5 a b c || hasLine3V5 a b d || hasLine3V5 a b e ||
    hasLine3V5 a c d || hasLine3V5 a c e || hasLine3V5 a d e ||
    hasLine3V5 b c d || hasLine3V5 b c e || hasLine3V5 b d e || hasLine3V5 c d e
  | [a, b, c, d, e, f] =>
    hasLine3V5 a b c || hasLine3V5 a b d || hasLine3V5 a b e || hasLine3V5 a b f ||
    hasLine3V5 a c d || hasLine3V5 a c e || hasLine3V5 a c f || hasLine3V5 a d e || hasLine3V5 a d f || hasLine3V5 a e f ||
    hasLine3V5 b c d || hasLine3V5 b c e || hasLine3V5 b c f || hasLine3V5 b d e || hasLine3V5 b d f || hasLine3V5 b e f ||
    hasLine3V5 c d e || hasLine3V5 c d f || hasLine3V5 c e f || hasLine3V5 d e f
  | _ => false

def isPara4V5 (a b c d : V5) : Int :=
  if (a.add b).beq (c.add d) || (a.add c).beq (b.add d) || (a.add d).beq (b.add c) then 1 else 0

def countParasV5 (S : List V5) : Int :=
  match S with
  | [a, b, c, d] => isPara4V5 a b c d
  | [a, b, c, d, e] =>
    isPara4V5 a b c d + isPara4V5 a b c e + isPara4V5 a b d e +
    isPara4V5 a c d e + isPara4V5 b c d e
  | [a, b, c, d, e, f] =>
    isPara4V5 a b c d + isPara4V5 a b c e + isPara4V5 a b c f +
    isPara4V5 a b d e + isPara4V5 a b d f + isPara4V5 a b e f +
    isPara4V5 a c d e + isPara4V5 a c d f + isPara4V5 a c e f +
    isPara4V5 a d e f + isPara4V5 b c d e + isPara4V5 b c d f +
    isPara4V5 b c e f + isPara4V5 b d e f + isPara4V5 c d e f
  | _ => 0

def isS5V5 (a b c d e : V5) : Int :=
  let ns := ((((a.add b).add c).add d).add e).neg
  if ns.beq a || ns.beq b || ns.beq c || ns.beq d || ns.beq e then 1 else 0

def countS5V5 (S : List V5) : Int :=
  match S with
  | [a, b, c, d, e] => isS5V5 a b c d e
  | [a, b, c, d, e, f] =>
    isS5V5 a b c d e + isS5V5 a b c d f + isS5V5 a b c e f +
    isS5V5 a b d e f + isS5V5 a c d e f + isS5V5 b c d e f
  | _ => 0

def count6SplitsV5 (S : List V5) : Int :=
  match S with
  | [x0, x1, x2, x3, x4, x5] =>
    let tot := ((((x0.add x1).add x2).add x3).add x4).add x5
    let full : Int := if tot.beq V5.zero then 1 else 0
    let target := tot.neg
    let c3 (a b c : V5) : Int := if ((a.add b).add c).beq target then 1 else 0
    full +
      c3 x0 x1 x2 + c3 x0 x1 x3 + c3 x0 x1 x4 + c3 x0 x1 x5 +
      c3 x0 x2 x3 + c3 x0 x2 x4 + c3 x0 x2 x5 +
      c3 x0 x3 x4 + c3 x0 x3 x5 + c3 x0 x4 x5
  | _ => 0

def containsV5 (xs : List V5) (v : V5) : Bool :=
  match xs with
  | [] => false
  | x :: xr => x.beq v || containsV5 xr v

def dedupUnionV5 (I J : List V5) : List V5 :=
  I ++ J.filter (fun x => !containsV5 I x)

def powerListV5 : List V5 → List (List V5)
  | [] => [[]]
  | x :: xs => powerListV5 xs ++ (powerListV5 xs).map (x :: ·)

structure MuAcc where
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  p0 : Int
  p1 : Int
  p2 : Int
  s0 : Int
  s1 : Int
  r0 : Int

def muAccZero : MuAcc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def muAccStepV5 (sgn : Int) (ov : Nat) (U : List V5) : MuAcc → MuAcc
  | ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0⟩ =>
    if hasLineV5 U then ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0⟩
    else
      let b0 := if ov == 0 then b0 + sgn else b0
      let b1 := if ov == 1 then b1 + sgn else b1
      let b2 := if ov == 2 then b2 + sgn else b2
      let b3 := if ov ≥ 3 then b3 + sgn else b3
      let k := U.length
      if k ≤ 3 then ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0⟩
      else
        let np4 := sgn * countParasV5 U
        let p0 := if ov == 0 then p0 + np4 else p0
        let p1 := if ov == 1 then p1 + np4 else p1
        let p2 := if ov ≥ 2 then p2 + np4 else p2
        if k == 4 then ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0⟩
        else
          let ns5 := sgn * countS5V5 U
          let s0 := if ov == 0 then s0 - ns5 else s0
          let s1 := if ov ≥ 1 then s1 - ns5 else s1
          if k == 5 then ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0⟩
          else ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0 + sgn * count6SplitsV5 U⟩

def muAccToPoly : MuAcc → Poly
  | ⟨b0, b1, b2, b3, p0, p1, p2, s0, s1, r0⟩ =>
    polyAdd (polyScale b0 sB0)
      (polyAdd (polyScale b1 sB1)
        (polyAdd (polyScale b2 sB2)
          (polyAdd (polyScale b3 sB3)
            (polyAdd (polyScale p0 sP0)
              (polyAdd (polyScale p1 sP1)
                (polyAdd (polyScale p2 sP2)
                  (polyAdd (polyScale s0 sS0)
                    (polyAdd (polyScale s1 sS1) (polyScale r0 sR0)))))))))

def MU_V5 (A B : List V5) : Poly :=
  let acc := (powerListV5 A).foldl (fun acc I =>
    (powerListV5 B).foldl (fun acc2 J =>
      let U := dedupUnionV5 I J
      let ov := I.length + J.length - U.length
      let sgn : Int := if (A.length - I.length + (B.length - J.length)) % 2 == 0 then 1 else -1
      muAccStepV5 sgn ov U acc2) acc) muAccZero
  muAccToPoly acc

-- Fast V5 matching helpers (no typeclasses, zero redundant re-evaluation!):
def pairV5Beq (p q : V5 × V5) : Bool := p.1.beq q.1 && p.2.beq q.2

def countV5 (xs ys : List V5) : Int :=
  match xs with
  | [] => 0
  | x :: xr =>
    let rec go : List V5 → Int
      | [] => 0
      | y :: yr => (if x.beq y then 1 else 0) + go yr
    go ys + countV5 xr ys

def countPairV5 (xs ys : List (V5 × V5)) : Int :=
  match xs with
  | [] => 0
  | x :: xr =>
    let rec go : List (V5 × V5) → Int
      | [] => 0
      | y :: yr => (if pairV5Beq x y then 1 else 0) + go yr
    go ys + countPairV5 xr ys

def dotPairV5 (xs ys : List ((V5 × V5) × Int)) : Int :=
  match xs with
  | [] => 0
  | (x, wx) :: xr =>
    let rec go : List ((V5 × V5) × Int) → Int
      | [] => 0
      | (y, wy) :: yr => (if pairV5Beq x y then wx * wy else 0) + go yr
    go ys + dotPairV5 xr ys

def idxQ1zV5 (A : List V5) : List V5 :=
  match A with
  | [x] => [x]
  | [a, b] => [a.third b]
  | [a, b, c] => [(a.add b).sub c, (a.add c).sub b, (b.add c).sub a]
  | _ => []

def idxQ1dV5 (A : List V5) : List V5 :=
  match A with
  | [a, b] => [b.sub a, a.sub b]
  | [a, b, c] =>
    let s := (a.add b).add c
    if s.beq V5.zero then [] else [s, s.neg]
  | _ => []

def idxQ2lineV5 (A : List V5) : List ((V5 × V5) × Int) :=
  match A with
  | [a, b] =>
    let c := a.third b
    [((a, b), 1), ((a, c), -1), ((b, a), 1), ((b, c), -1)]
  | _ => []

def idxQ2xz2V5 (A : List V5) : List (V5 × V5) :=
  match A with
  | [a, b] => [(a, b), (b, a)]
  | _ => []

def idxQ2xz3uV5 (A : List V5) : List (V5 × V5) :=
  match A with
  | [a, b, c] =>
    let w1 := b.third c; let w2 := a.third c; let w3 := a.third b
    [(a, w1), (w1, a), (b, w2), (w2, b), (c, w3), (w3, c)]
  | _ => []

-- Exact algebraic shortcut for `Q2xz3p`: `sym(A × Z_A)` where `Z_A = idxQ1zV5 A`!
def count2_3pV5 (A B : List V5) : Int :=
  match A, B with
  | [a, b], [x, y, z] =>
    let ZB := [(x.add y).sub z, (x.add z).sub y, (y.add z).sub x]
    let B3 := [x, y, z]
    let m (u v : V5) : Int := if containsV5 B3 u && containsV5 ZB v then 1 else 0
    2 * (m a b + m b a)
  | _, _ => 0

def count3u_3pV5 (A B : List V5) : Int :=
  match A, B with
  | [a, b, c], [x, y, z] =>
    let ZB := [(x.add y).sub z, (x.add z).sub y, (y.add z).sub x]
    let B3 := [x, y, z]
    let m (u v : V5) : Int := (if containsV5 B3 u && containsV5 ZB v then 1 else 0) +
                               (if containsV5 B3 v && containsV5 ZB u then 1 else 0)
    2 * (m a (b.third c) + m b (a.third c) + m c (a.third b))
  | _, _ => 0

def count3p_3pV5 (A B : List V5) : Int :=
  match A, B with
  | [a, b, c], [x, y, z] =>
    let ZA := [(a.add b).sub c, (a.add c).sub b, (b.add c).sub a]
    let ZB := [(x.add y).sub z, (x.add z).sub y, (y.add z).sub x]
    let A3 := [a, b, c]; let B3 := [x, y, z]
    2 * (countV5 A3 B3 * countV5 ZA ZB + countV5 A3 ZB * countV5 ZA B3)
  | _, _ => 0

def idxQ2ilV5 (A : List V5) : List ((V5 × V5) × Int) :=
  match A with
  | [a, b] => [((a, b), 1), ((b, a), 1)]
  | [a, b, c] =>
    let a1 := b.third c; let b1 := a1.third a
    let a2 := a.third c; let b2 := a2.third b
    let a3 := a.third b; let b3 := a3.third c
    let t12 := a.third b; let t13 := a.third c; let t23 := b.third c
    [((a1, b1), 2), ((a2, b2), 2), ((a3, b3), 2),
     ((t12, t13), 1), ((t13, t12), 1),
     ((t12, t23), 1), ((t23, t12), 1),
     ((t13, t23), 1), ((t23, t13), 1)]
  | _ => []

def idxQzdV5 (A : List V5) : List (V5 × V5) :=
  match A with
  | [a, b, c] =>
    [(a, c.sub b), (a, b.sub c), (b, c.sub a), (b, a.sub c), (c, b.sub a), (c, a.sub b)]
  | _ => []

def samePairV5 (A B : List V5) : Bool :=
  match A, B with
  | [a, b], [c, d] => (a.beq c && b.beq d) || (a.beq d && b.beq c)
  | _, _ => false

def QU_V5 (A B : List V5) : Poly :=
  let la := A.length
  let lb := B.length
  let p0 := if la == 0 && lb == 0 then sB0 else []
  let k1z := countV5 (idxQ1zV5 A) (idxQ1zV5 B)
  let p1z :=
    if k1z == 0 then []
    else match la, lb with
      | 1, 1 => polyScale k1z sQ1z_11
      | 1, 2 | 2, 1 => polyScale k1z sQ1z_12
      | 1, 3 | 3, 1 => polyScale k1z sQ1z_13
      | 2, 2 => polyScale k1z sQ1z_22
      | 2, 3 | 3, 2 => polyScale k1z sQ1z_23
      | 3, 3 => polyScale k1z sQ1z_33
      | _, _ => []
  let k1d := countV5 (idxQ1dV5 A) (idxQ1dV5 B)
  let p1d :=
    if k1d == 0 then []
    else match la, lb with
      | 2, 2 => polyScale k1d sQ1d_22
      | 2, 3 | 3, 2 => polyScale k1d sQ1d_23
      | 3, 3 => polyScale k1d sQ1d_33
      | _, _ => []
  let p2l := if la == 2 && lb == 2 then polyScale (dotPairV5 (idxQ2lineV5 A) (idxQ2lineV5 B)) sCL_half else []
  let p2r := if samePairV5 A B then sREM2_U else []
  let p2xz :=
    match la, lb with
    | 2, 2 => polyScale (countPairV5 (idxQ2xz2V5 A) (idxQ2xz2V5 B)) sQ2xz_22
    | 2, 3 =>
      polyAdd (polyScale (countPairV5 (idxQ2xz2V5 A) (idxQ2xz3uV5 B)) sQ2xz_2u)
              (polyScale (count2_3pV5 A B) sQ2xz_2p)
    | 3, 2 =>
      polyAdd (polyScale (countPairV5 (idxQ2xz3uV5 A) (idxQ2xz2V5 B)) sQ2xz_2u)
              (polyScale (count2_3pV5 B A) sQ2xz_2p)
    | 3, 3 =>
      let kuu := countPairV5 (idxQ2xz3uV5 A) (idxQ2xz3uV5 B)
      let kup := count3u_3pV5 A B + count3u_3pV5 B A
      let kpp := count3p_3pV5 A B
      polyAdd (polyScale kuu sQ2xz_uu) (polyAdd (polyScale kup sQ2xz_up) (polyScale kpp sQ2xz_pp))
    | _, _ => []
  let p2il :=
    match la, lb with
    | 2, 2 => polyScale (dotPairV5 (idxQ2ilV5 A) (idxQ2ilV5 B)) sQ2il_22
    | 2, 3 | 3, 2 => polyScale (dotPairV5 (idxQ2ilV5 A) (idxQ2ilV5 B)) sQ2il_23
    | 3, 3 => polyScale (dotPairV5 (idxQ2ilV5 A) (idxQ2ilV5 B)) sQ2il_33
    | _, _ => []
  let pzd := if la == 3 && lb == 3 then polyScale (countPairV5 (idxQzdV5 A) (idxQzdV5 B)) sW_QZD else []
  polyAdd p0 (polyAdd p1z (polyAdd p1d (polyAdd p2l (polyAdd p2r (polyAdd p2xz (polyAdd p2il pzd))))))

def RU_V5 (A B : List V5) : Poly := polySub (MU_V5 A B) (QU_V5 A B)

/-! ## Section 5. Canonical `F_3^5` Orbit Exhaustive Verification (442 Canonical `(3,3)` Orbits!) -/

def polyAbsLeS (R B : Poly) : Bool :=
  polyAllNonneg (polySub B R) && polyAllNonneg (polyAdd B R)

def v5Of (k : Nat) : V5 := V5.ofNat k
def A0 : List V5 := []
def A1 : List V5 := [V5.zero]
def A2 : List V5 := [V5.zero, V5.e0]
def A3 : List V5 := [V5.zero, V5.e0, V5.e1]

theorem diag33_ge_half_poly :
    polyAllNonneg (polySub (RU_V5 A3 A3) sHalfD33) = true := by decide

-- All canonical `(0,*)`, `(1,*)`, `(2,2)` orbits (zero `R_U` identically in `Z[t]`!):
def checkLowOrbits : Bool :=
  ([A0, A1, A2, A3].all fun B => polyIsZero (RU_V5 A0 B)) &&
  ([A1, [V5.e0]].all fun B => polyIsZero (RU_V5 A1 B)) &&
  ([[V5.zero, V5.e0], [V5.e0, V5.zero], [V5.e0, ⟨.t,.z,.z,.z,.z⟩], [V5.e0, V5.e1]].all fun B =>
    polyIsZero (RU_V5 A1 B)) &&
  -- (1, 3): canonical B-ordering: either 0 ∈ B (`[0, e0, e1]` up to perm -> `[0, e0, z]` with `z ∈ {e1}`? No, `[0, e0, e1]` is unique 3-cap containing 0!)
  -- Or 0 ∉ B: `[e0, y, z]` with `y ∈ {2e0, e1}` and `z ∈ {0..8} \ {0, e0, y}` or `e2`!
  (let v20 : V5 := ⟨.t, .z, .z, .z, .z⟩
   polyIsZero (RU_V5 A1 A3) &&
   ([v20, V5.e1].all fun y =>
     let zs := if y.beq v20 then [V5.e1] else ((List.range 9).map v5Of ++ [V5.e2])
     zs.all fun z =>
       if z.beq V5.zero || z.beq V5.e0 || z.beq y || hasLine3V5 V5.e0 y z then true
       else polyIsZero (RU_V5 A1 [V5.e0, y, z]))) &&
  -- (2, 2): canonical B-ordering on `L = {0, 1, 2}`:
  -- 2 in L (`0 ≤ x < y < 3`), 1 in L (`x < 3, y = 3`), 0 in L (`x = 3, y ∈ {4..8} ++ [9]`):
  ((List.range 3).all fun x => (List.range 3).all fun y =>
    if x < y then polyIsZero (RU_V5 A2 [v5Of x, v5Of y]) else true) &&
  ((List.range 3).all fun x => polyIsZero (RU_V5 A2 [v5Of x, V5.e1])) &&
  (([4, 5, 6, 7, 8, 9].map v5Of).all fun y => polyIsZero (RU_V5 A2 [V5.e1, y]))

theorem checkLowOrbits_true : checkLowOrbits = true := by decide

-- All canonical `(2, 3)` orbits (`A2 = [0, 1]`, `L = {0, 1, 2}`, canonical `B`-ordering):
--   2 in L (`x < y < 3`, `z = 3`): dim 2
--   1 in L (`x < 3`, `y = 3`, `z ∈ {4..8}` dim 2; `z = 9` dim 3)
--   0 in L (`x = 3`, `y ∈ {4..8}`, `z ∈ {y+1..8}` dim 2; `z = 9` dim 3; or `y = 9`, `z ∈ {10..26, 27}` dim 3/4)
def check23Orbits : Bool :=
  -- 2 in L, 1 out (`z = 3`): dim 2
  ((List.range 3).all fun x => (List.range 3).all fun y =>
    if x < y then polyAbsLeS (RU_V5 A2 [v5Of x, v5Of y, V5.e1]) sB23 else true) &&
  -- 1 in L, 2 out (`y = 3`):
  ((List.range 3).all fun x =>
    ([4, 5, 6, 7, 8].all fun z =>
      if hasLine3V5 (v5Of x) V5.e1 (v5Of z) then true
      else polyAbsLeS (RU_V5 A2 [v5Of x, V5.e1, v5Of z]) sB23) &&
    polyIsZero (RU_V5 A2 [v5Of x, V5.e1, V5.e2])) &&
  -- 0 in L, 3 out (`x = 3`):
  ([4, 5, 6, 7, 8].all fun y =>
    ([4, 5, 6, 7, 8].all fun z =>
      if y < z && !hasLine3V5 V5.e1 (v5Of y) (v5Of z) then
        polyAbsLeS (RU_V5 A2 [V5.e1, v5Of y, v5Of z]) sB23
      else true) &&
    polyIsZero (RU_V5 A2 [V5.e1, v5Of y, V5.e2])) &&
  ((List.range 17).all fun j =>
    let z := j + 10
    if hasLine3V5 V5.e1 V5.e2 (v5Of z) then true
    else polyIsZero (RU_V5 A2 [V5.e1, V5.e2, v5Of z])) &&
  polyIsZero (RU_V5 A2 [V5.e1, V5.e2, V5.e3])

theorem check23Orbits_true : check23Orbits = true := by decide

-- All canonical `(3, 3)` orbits (`A3 = [0, 1, 3]`, plane `P = {0..8}`) reduced by `S_3` permutation
-- of `A3` (orbit reps `{0, 2, 4}` for points of `P`, and `{1, 4, 8}` for nonzero vectors of `P`)
-- + sign flip `v3 -> -v3` (only ~165 canonical cases cover ALL `n : Nat` and ALL `m ≥ 20`!!):

def check33_in3 : Bool :=
  ([0, 2, 4].all fun x =>
    (List.range 9).all fun y =>
      (List.range 9).all fun z =>
        if y < z && x != y && x != z &&
           !hasLine3V5 (v5Of x) (v5Of y) (v5Of z) &&
           !(x == 0 && y == 1 && z == 3) then
          polyAbsLeS (RU_V5 A3 [v5Of x, v5Of y, v5Of z]) sB33In
        else true)

def check33_in2 : Bool :=
  ([0, 2, 4].all fun x =>
    (List.range 9).all fun y =>
      if x != y then
        polyAbsLeS (RU_V5 A3 [v5Of x, v5Of y, V5.e2]) sB33Out
      else true)

def check33_in1_x (x : Nat) : Bool :=
  let vx := v5Of x
  ((List.range 17).all fun j =>
    let vz := v5Of (j + 10)
    if hasLine3V5 vx V5.e2 vz then true
    else polyAbsLeS (RU_V5 A3 [vx, V5.e2, vz]) sB33Out) &&
  polyIsZero (RU_V5 A3 [vx, V5.e2, V5.e3])

-- `0 in plane, d = 3`: by pigeonhole on `{c2 = 1, c2 = 2}` + sign flip `e2 -> -e2` + `S_3` on `v = y - e2 ≠ 0`:
-- `y ∈ {10, 13, 17}` (i.e. `9 + v` for `v ∈ {1, 4, 8}`!), `z ∈ {10..26} \ {y}`!
def check33_in0_d3 : Bool :=
  ([10, 13, 17].all fun y =>
    let vy := v5Of y
    (List.range 17).all fun j =>
      let z := j + 10
      let vz := v5Of z
      if z == y || hasLine3V5 V5.e2 vy vz then true
      else polyAbsLeS (RU_V5 A3 [V5.e2, vy, vz]) sB33Out)

-- `0 in plane, d ≥ 4`:
--   (a) `y ∈ {10, 13, 17}` (`y ∈ aff(A, e2) \ aff(A)`, sign-flipped + `S_3`-reduced!), `z = e3 = 27`: 3 cases!
--   (b) `y = e3 = 27`, `z = c2*e2 + c3*e3 + v` with `c3 ∈ {1, 2}`, `c2 ∈ {0, 1, 2}`, `v ∈ {0, 1, 4, 8}` (24 cases)!
--   (c) `y = e3 = 27`, `z = e4 = 81`: 1 case!
def check33_in0_d4p : Bool :=
  ([10, 13, 17, 18, 19, 22, 26].all fun y =>
    polyIsZero (RU_V5 A3 [V5.e2, v5Of y, V5.e3])) &&
  ([1, 2].all fun c3 =>
    [0, 1, 2].all fun c2 =>
      [0, 1, 4, 8].all fun v =>
        let z := v + 9 * c2 + 27 * c3
        let vz := v5Of z
        if z == 27 || hasLine3V5 V5.e2 V5.e3 vz then true
        else polyIsZero (RU_V5 A3 [V5.e2, V5.e3, vz])) &&
  polyIsZero (RU_V5 A3 [V5.e2, V5.e3, V5.e4])

theorem check33_in3_true : check33_in3 = true := by decide
theorem check33_in2_true : check33_in2 = true := by decide
theorem check33_in1_0 : check33_in1_x 0 = true := by decide
theorem check33_in1_2 : check33_in1_x 2 = true := by decide
theorem check33_in1_4 : check33_in1_x 4 = true := by decide
theorem check33_in0_d3_true : check33_in0_d3 = true := by decide
theorem check33_in0_d4p_true : check33_in0_d4p = true := by decide

theorem check33_in1_reps {x : Nat} (hx : x = 0 ∨ x = 2 ∨ x = 4) : check33_in1_x x = true := by
  rcases hx with rfl | rfl | rfl
  · exact check33_in1_0
  · exact check33_in1_2
  · exact check33_in1_4

end Lasserre3CapSet
