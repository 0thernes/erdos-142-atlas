/-!
# Zero-Mathlib Pure-Kernel Certificate Engine (`RowMemoryBehrend.CertCore`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Self-contained pure-Lean-4 (`Init` only, ZERO Mathlib imports) verification engine for the
`n = 24,576`, `j0 = 9,058`, `j1 = 10,352`, `den = 13,587`, `last = 32,768 = 2^15`
one-row-memory Behrend `4c` witness. All checks execute inside the Lean 4 kernel via `decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend.Cert

/-- Complete binary lookup tree of arbitrary-precision integers (depth 15 stores `32,768` entries). -/
inductive NTree where
  | leaf (v : Int)
  | node (l r : NTree)

/-- Lookup `idx < 2^depth` in a depth-`depth` `NTree`. -/
def NTree.get : Nat → NTree → Nat → Int
  | 0, .leaf v, _ => v
  | 0, .node l _, _ => NTree.get 0 l 0
  | _ + 1, .leaf v, _ => v
  | d + 1, .node l r, idx =>
      let half := 1 <<< d
      if idx < half then NTree.get d l idx else NTree.get d r (idx - half)

/-- Balanced depth-`d` universal boolean check over `[base, base + 2^d)`. -/
def checkAllPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f =>
      checkAllPow2 d base f && checkAllPow2 d (base + (1 <<< d)) f

/-- Structurally recursive balanced check over `[base, base + 2^d) ∩ [lo, hi)` (ZERO Acc.rec!). -/
def checkRangePow2 : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, base, lo, hi, f => if lo ≤ base && base < hi then f base else true
  | d + 1, base, lo, hi, f =>
      let mid := base + (1 <<< d)
      (if lo < mid then checkRangePow2 d base lo hi f else true) &&
      (if mid < hi then checkRangePow2 d mid lo hi f else true)

/-- Balanced structurally-recursive boolean check over `[lo, hi) ⊆ [0, 32768)`. -/
def checkRange (lo hi : Nat) (f : Nat → Bool) : Bool :=
  checkRangePow2 15 0 lo hi f

/-- Fixed integer grid & scaling constants. -/
def nC : Int := 24576
def firstC : Nat := 22640
def lastC : Nat := 32768
def unitC : Int := 1100000000000
def denC : Int := 13587
def den2C : Int := 184606569
def rPosC : Int := 290028102
def rCentC : Int := 246142092

/-- Witness entry `w[i]` for `0 ≤ i ≤ 32768` (`w[32768] = unitC`). -/
def wAt (w : NTree) (i : Nat) : Int :=
  if i < lastC then w.get 15 i else unitC

/-- Scaled primitive `d^2 * sums[idx] + 2 * d * rem * w[idx] + rem^2 * (w[idx+1] - w[idx])`
at non-negative integer locator `pos = idx * d + rem`. -/
def primPos (w s : NTree) (pos d : Int) : Int :=
  let idx := (pos / d).toNat
  let rem := pos % d
  let wi := wAt w idx
  let w1 := wAt w (idx + 1)
  let si := s.get 15 idx
  d * d * si + 2 * d * rem * wi + rem * rem * (w1 - wi)

/-! ### Exact Ordinary-Node Integer Multipliers (`D_ALL` = 58-digit common denominator) -/

def D_ORD : Int := 1009454043421015169583099555465501081600000000000000000000
def C_base : Int := 25283985387240154595328000000000
def C_inner : Int := -379303750000000000
def C_p1 : Int := 283295516650983600585937500000
def C_p2 : Int := 22873652374267578125
def C_q1 : Int := -24731338008743636143596679687500000
def C_q2 : Int := 2610514535751342773437500
def C_chi_neg : Int := -3111342318555139524768481668812993280000000
def C_chi_pos : Int := -9333276692265718757685052317345945600000000
def C_mix : Int := -554998046661783067209398887227325415424000000
def C_aux : Int := -532733269724591022720333010370605204799225856

/-- Pure-`Int` zero-`gcd` check of `D_ORD * (R_B^* W(x_i) - aux * W(x_i)) ≥ 0` at ordinary node `i`. -/
def checkOrdNode (w s : NTree) (i : Nat) : Bool :=
  let xN : Int := (i : Int) - 12288
  let gx_s : Int := -2304 * xN
  let bxm_s : Int := 16128 * xN - 166957056
  let A_pos : Int := max gx_s bxm_s + 55652352
  let bgx_s : Int := 18432 * xN
  let U_pos : Int := A_pos + 333914112 + min 0 bgx_s
  let D_pos : Int := 500871168 - 2 * A_pos
  let E_pos : Int := D_pos - 2 * min 166957056 (max 0 bgx_s)
  let base_int : Int :=
    2 * (primPos w s U_pos denC - primPos w s A_pos denC) +
    primPos w s D_pos denC - primPos w s E_pos denC
  let tp : Int := min rPosC U_pos
  let up : Int := A_pos
  let vp : Int := rPosC
  let yp : Int := min rPosC E_pos
  let inner_int : Int :=
    primPos w s (1140817563648 - 2304 * tp) den2C -
    primPos w s (1140817563648 - 2304 * up) den2C -
    primPos w s (1140817563648 - 2304 * vp) den2C +
    primPos w s (1140817563648 - 2304 * yp) den2C
  let tc : Int := 2 * tp - 333914112
  let uc : Int := 2 * up - 333914112
  let vc : Int := 2 * vp - 333914112
  let yc : Int := 2 * yp - 333914112
  let p2_int : Int := tc * tc - uc * uc - vc * vc + yc * yc
  let p3_int : Int := tc * tc * tc - uc * uc * uc - vc * vc * vc + yc * yc * yc
  let q1_int : Int := (rCentC - uc) + 2 * (rCentC - yc)
  let q2_int : Int := (rCentC * rCentC - uc * uc) + 2 * (rCentC * rCentC - yc * yc)
  let c_chi_t : Int := if xN > 0 then C_chi_pos else C_chi_neg
  let xAbs : Int := if xN ≥ 0 then xN else -xN
  let xSq : Int := xN * xN
  let val : Int :=
    C_base * base_int +
    C_inner * xN * inner_int +
    C_p1 * xN * p2_int +
    C_p2 * xN * p3_int +
    C_q1 * xSq * q1_int +
    C_q2 * xSq * q2_int +
    c_chi_t * xSq +
    C_mix * xAbs +
    C_aux * wAt w i
  decide (0 ≤ val)

/-! ### Prefix-Sum Recurrence, Global Table Bounds, Affine Slope, Chi Box, and S-Proxy -/

/-- Verify prefix sums `s, s2, s3` at cell `i < 32768`. -/
def checkPrefixCell (w s s2 s3 : NTree) (i : Nat) : Bool :=
  if i + 1 < lastC then
    let u := wAt w i
    let v := wAt w (i + 1)
    let si := s.get 15 i
    let s2i := s2.get 15 i
    let s3i := s3.get 15 i
    decide (s.get 15 (i + 1) = si + u + v) &&
    decide (s2.get 15 (i + 1) = s2i + 3 * si + 2 * u + v) &&
    decide (s3.get 15 (i + 1) = s3i + 4 * s2i + 6 * si + 3 * u + v)
  else true

/-- Verify global bounds `3/20 ≤ W ≤ 1`, slope bounds `W' ∈ [-3/1000, 108/100]`,
`W|_[0.25, 0.8333333333333334] ≥ 4/5`, and `W = 1` on `[1/(2B)+T/B, 5/6]` at every cell `i < 32768`. -/
def checkTableCell (w : NTree) (i : Nat) : Bool :=
  let u := wAt w i
  let v := wAt w (i + 1)
  let diff := v - u
  decide (3 * unitC ≤ 20 * u) &&
  decide (u ≤ unitC) &&
  decide (-3 * unitC ≤ 1000 * nC * diff) &&
  decide (100 * nC * diff ≤ 108 * unitC) &&
  (if i ≥ 18432 then decide (4 * unitC ≤ 5 * u) else true) &&
  (if i ≥ 22860 then decide (u = unitC) else true)

/-- Verify affine slope `W'(s) ≤ b0 + b1*s` and `W(s) ≤ 42/100` on cells `2395 .. 6345` covering `[A_lo, A_hi]`. -/
def checkAffineCell (w : NTree) (i : Nat) : Bool :=
  let u := wAt w i
  let v := wAt w (i + 1)
  decide (100 * u ≤ 42 * unitC) &&
  decide (100 * nC * (v - u) ≤ (130 * nC + 85 * ((i : Int) - 12288)) * unitC)

/-- Verify `W ≤ 26/100` on cells `2374 .. 2746` covering `[Ac_lo, Ac_hi]` for the `χ` bound. -/
def checkChiCell (w : NTree) (i : Nat) : Bool :=
  decide (100 * wAt w i ≤ 26 * unitC)

/-- Verify piecewise linearity of `W` on the 20 mark pieces (`22640 .. 22860`) and `H' ≤ 1/16`. -/
def checkMarkPieces (w : NTree) : Bool :=
  checkRange 0 20 fun p =>
    let base := firstC + 11 * p
    let u0 := wAt w base
    let u1 := wAt w (base + 11)
    -- `16 * 20 * (u1 - u0) ≤ T * unit = (55 / 5176) * unit`
    decide (16 * 20 * 5176 * (u1 - u0) ≤ 55 * unitC) &&
    checkRange 1 11 fun r =>
      decide (11 * (wAt w (base + r) - u0) = (r : Int) * (u1 - u0))

/-- Exact integer S-proxy constants for `|S(s_k) - (α0 + α1 * s_k)| ≤ 8499 / 10^8` at grid breakpoints `k ∈ [5104, 5773]`. -/
def D_SP : Int := 462820168769627750400000000
def SP_w : Int := 362387865600000
def SP_0 : Int := -123869189969503171117056000
def SP_1 : Int := -17061144971658189248000
def SP_2 : Int := 3958247989609375
def SP_tol : Int := 39335086143730662506496

def checkSProxyGridCell (w : NTree) (k : Nat) : Bool :=
  let uK : Int := (k : Int) - 4096
  let val : Int := SP_w * wAt w k + SP_0 + SP_1 * uK + SP_2 * uK * uK
  decide (-SP_tol ≤ val && val ≤ SP_tol)

/-! ### Exact Rational Pair `QInt` (Used ONLY for 2 Breakpoints, 2 S-Proxy Endpoints, and 21 Mark Knots) -/

/-- Exact rational pair `num / den` (invariant `den > 0`). -/
structure QInt where
  num : Int
  den : Int
  deriving DecidableEq

def QInt.red (q : QInt) : QInt :=
  let g : Int := Int.ofNat (Nat.gcd q.num.natAbs q.den.natAbs)
  if g ≤ 1 then q else ⟨q.num / g, q.den / g⟩

def QInt.mk' (a b : Int) : QInt :=
  if b < 0 then QInt.red ⟨-a, -b⟩ else QInt.red ⟨a, b⟩

def QInt.add (x y : QInt) : QInt := QInt.red ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩
def QInt.sub (x y : QInt) : QInt := QInt.red ⟨x.num * y.den - y.num * x.den, x.den * y.den⟩
def QInt.mul (x y : QInt) : QInt := QInt.red ⟨x.num * y.num, x.den * y.den⟩
def QInt.div (x y : QInt) : QInt := QInt.mk' (x.num * y.den) (x.den * y.num)
def QInt.neg (x : QInt) : QInt := ⟨-x.num, x.den⟩
def QInt.abs (x : QInt) : QInt := if x.num < 0 then ⟨-x.num, x.den⟩ else x
def QInt.le (x y : QInt) : Bool := decide (x.num * y.den ≤ y.num * x.den)
def QInt.lt (x y : QInt) : Bool := decide (x.num * y.den < y.num * x.den)
def QInt.min (x y : QInt) : QInt := if QInt.le x y then x else y
def QInt.max (x y : QInt) : QInt := if QInt.le x y then y else x

instance : Add QInt := ⟨QInt.add⟩
instance : Sub QInt := ⟨QInt.sub⟩
instance : Mul QInt := ⟨QInt.mul⟩
instance : Div QInt := ⟨QInt.div⟩
instance : Neg QInt := ⟨QInt.neg⟩

def qOfInt (a : Int) : QInt := ⟨a, 1⟩
def qB : QInt := ⟨768, 647⟩
def qG : QInt := ⟨-768, 4529⟩
def qT : QInt := ⟨55, 5176⟩
def qKappa : QInt := ⟨67, 10000⟩
def qR : QInt := ⟨4529, 12288⟩
def qLo : QInt := ⟨-1, 3⟩
def qHi : QInt := ⟨2, 3⟩
def qHalf : QInt := ⟨1, 2⟩
def qLam : QInt := ⟨116103669, 200000000⟩
def qG0 : QInt := ⟨153354250, 348311007⟩
def qG1 : QInt := ⟨-10880000000, 175277838967⟩
def qP1 : QInt := ⟨95471, 300000⟩
def qP2 : QInt := ⟨364296, 14153125⟩
def qAlpha0 : QInt := ⟨26764, 100000⟩
def qAlpha1 : QInt := ⟨-15179, 100000⟩
def qChiNeg : QInt := ⟨4147, 100000⟩
def qChiPos : QInt := ⟨311, 2500⟩
def qMix : QInt := ⟨301, 1000000⟩

/-- Exact piecewise-linear `W(x)` evaluated at rational `x ∈ [-1/2, 5/6]`. -/
def evalWQ (w : NTree) (x : QInt) : QInt :=
  let qNum := nC * (2 * x.num + x.den)
  let qDen := 2 * x.den
  let idx := (qNum / qDen).toNat
  let rem := qNum % qDen
  let wi := wAt w idx
  let w1 := wAt w (idx + 1)
  QInt.red ⟨qDen * wi + rem * (w1 - wi), unitC * qDen⟩

/-- Exact 1st, 2nd, 3rd primitives `(P(x), H(x), J(x))` at rational `x ∈ [-1/2, 5/6]`. -/
def evalPHJQ (w s s2 s3 : NTree) (x : QInt) : QInt × QInt × QInt :=
  let qNum := nC * (2 * x.num + x.den)
  let qDen := 2 * x.den
  let idx := (qNum / qDen).toNat
  let rem := qNum % qDen
  let wi := wAt w idx
  let del := wAt w (idx + 1) - wi
  let si := s.get 15 idx
  let s2i := s2.get 15 idx
  let s3i := s3.get 15 idx
  let d2 := qDen * qDen
  let d3 := d2 * qDen
  let d4 := d3 * qDen
  let r2 := rem * rem
  let r3 := r2 * rem
  let r4 := r3 * rem
  let pN := d2 * si + 2 * qDen * rem * wi + r2 * del
  let hN := d3 * s2i + 3 * d2 * rem * si + 3 * qDen * r2 * wi + r3 * del
  let jN := d4 * s3i + 4 * d3 * rem * s2i + 6 * d2 * r2 * si + 4 * qDen * r3 * wi + r4 * del
  (QInt.red ⟨pN, 2 * nC * unitC * d2⟩,
   QInt.red ⟨hN, 6 * nC * nC * unitC * d3⟩,
   QInt.red ⟨jN, 24 * nC * nC * nC * unitC * d4⟩)

def evalPQ (w s : NTree) (x : QInt) : QInt :=
  let qNum := nC * (2 * x.num + x.den)
  let qDen := 2 * x.den
  let idx := (qNum / qDen).toNat
  let rem := qNum % qDen
  let wi := wAt w idx
  let del := wAt w (idx + 1) - wi
  let si := s.get 15 idx
  let d2 := qDen * qDen
  QInt.red ⟨d2 * si + 2 * qDen * rem * wi + rem * rem * del, 2 * nC * unitC * d2⟩

/-- Exact edge quadruple `(A, U, D, E)` at `(x, b)`. -/
def edgesQ (x b : QInt) : QInt × QInt × QInt × QInt :=
  let A := QInt.max (qG * x) (b * x - qHalf) + qLo
  let bgx := (b - qG) * x
  let U := A + qOfInt 1 + QInt.min (qOfInt 0) bgx
  let D := (qOfInt (-2)) * A
  let E := D - (qOfInt 2) * QInt.min qHalf (QInt.max (qOfInt 0) bgx)
  (A, U, D, E)

def quadIntQ (u : QInt) : QInt :=
  qG0 * (qR - u) + qG1 * (qR * qR - u * u) / qOfInt 2

/-- Exact `R_B^* W(x)` evaluated at rational `x`. -/
def evalRstarQ (w s : NTree) (x : QInt) : QInt :=
  let (A, U, D, E) := edgesQ x qB
  let E0 := QInt.min qR E
  let tp := QInt.min qR U
  let baseV := ((qOfInt 2) * (evalPQ w s U - evalPQ w s A) + evalPQ w s D - evalPQ w s E) / qOfInt 4
  let pSum := evalPQ w s (qG * tp + qLo) - evalPQ w s (qG * A + qLo) -
              evalPQ w s (qG * qR + qLo) + evalPQ w s (qG * E0 + qLo)
  let polyF := qP1 * (tp * tp - A * A - qR * qR + E0 * E0) / qOfInt 2 +
               qP2 * (tp * tp * tp - A * A * A - qR * qR * qR + E0 * E0 * E0) / qOfInt 3
  let jV := (pSum / qG + qKappa * polyF) / ((qOfInt 2) * qLam)
  let chiC := if QInt.lt (qOfInt 0) x then qChiPos else qChiNeg
  let ch := quadIntQ A / qOfInt 2 + quadIntQ E0 + chiC
  baseV + qKappa * x * jV / qOfInt 2 - qKappa * qKappa * (ch * x * x + qMix * QInt.abs x)

/-- Exact check `R_B^* W(x) ≥ lam * W(x) + curvUB / (8 * n^2)` at a non-grid breakpoint `x`. -/
def checkBreakpointQ (w s : NTree) (x : QInt) : Bool :=
  let margin : QInt := ⟨250, 100 * 8 * nC * nC⟩
  QInt.le (qLam * evalWQ w x + margin) (evalRstarQ w s x)

/-- Exact check `|S(s) - (α0 + α1 * s)| ≤ 8499 / 10^8` at rational endpoint `s`. -/
def checkSProxyEndpointQ (w : NTree) (sv : QInt) : Bool :=
  let sVal := (evalWQ w (qG * sv + qLo) + qKappa * sv * (qP1 + qP2 * sv)) / ((qOfInt 2) * qLam)
  let diff := QInt.abs (sVal - (qAlpha0 + qAlpha1 * sv))
  QInt.le diff ⟨8499, 100000000⟩

/-- Exact average `(H(y) - H(x)) / (y - x)` (or `P(x)` when `x = y`). -/
def averageQ (w s s2 s3 : NTree) (x y : QInt) : QInt :=
  let (px, hx, _) := evalPHJQ w s s2 s3 x
  if x == y then px else
    let (_, hy, _) := evalPHJQ w s s2 s3 y
    (hy - hx) / (y - x)

/-- Exact moment integral on a smooth subinterval `[x, y]` for linear endpoint `p ↦ q_`. -/
def momentQ (w s s2 s3 : NTree) (x y p q_ : QInt) (d2 d3 d4 d5 : QInt) : QInt :=
  let m := (q_ - p) / (y - x)
  let c := p - m * x
  let v := qG * p + qLo
  let mass :=
    if m.num == 0 then
      let (pv, _, _) := evalPHJQ w s s2 s3 v
      d2 * pv
    else
      let (_, hx, jx) := evalPHJQ w s s2 s3 v
      let (_, hy, jy) := evalPHJQ w s s2 s3 (qG * q_ + qLo)
      let sl := qG * m
      (y * hy - x * hx) / sl - (jy - jx) / (sl * sl)
  let poly2 := m * m * d4 + (qOfInt 2) * m * c * d3 + c * c * d2
  let poly3 := m * m * m * d5 + (qOfInt 3) * m * m * c * d4 + (qOfInt 3) * m * c * c * d3 + c * c * c * d2
  (mass / qG + qKappa * (qP1 * poly2 / qOfInt 2 + qP2 * poly3 / qOfInt 3)) / ((qOfInt 2) * qLam)

/-- Exact integral of `x^2 * quad_int(line(x))` on `[x, y]`. -/
def intX2QuadQ (x y p q_ : QInt) (d3 d4 d5 : QInt) : QInt :=
  let m := (q_ - p) / (y - x)
  let c := p - m * x
  (qG0 * qR + qG1 * qR * qR / qOfInt 2) * d3 -
  qG0 * (m * d4 + c * d3) -
  (qG1 / qOfInt 2) * (m * m * d5 + (qOfInt 2) * m * c * d4 + c * c * d3)

/-- Exact mark subinterval contribution on `[x, y]` at slope `b`. -/
def markSubQ (w s s2 s3 : NTree) (x y b : QInt) : QInt :=
  let (Ax, Ux, Dx, Ex) := edgesQ x b
  let (Ay, Uy, Dy, Ey) := edgesQ y b
  let E0x := QInt.min qR Ex
  let E0y := QInt.min qR Ey
  let sidePos : Bool := QInt.le (qOfInt 0) x
  let chiC := if sidePos then qChiPos else qChiNeg
  let x2 := x * x; let x3 := x2 * x; let x4 := x3 * x; let x5 := x4 * x
  let y2 := y * y; let y3 := y2 * y; let y4 := y3 * y; let y5 := y4 * y
  let d2 := (y2 - x2) / qOfInt 2
  let d3 := (y3 - x3) / qOfInt 3
  let d4 := (y4 - x4) / qOfInt 4
  let d5 := (y5 - x5) / qOfInt 5
  let aAvg := averageQ w s s2 s3 Ax Ay
  let uAvg := averageQ w s s2 s3 Ux Uy
  let dAvg := averageQ w s s2 s3 Dx Dy
  let eAvg := averageQ w s s2 s3 Ex Ey
  let main := (y - x) * ((qOfInt 2) * (uAvg - aAvg) + dAvg - eAvg) / qOfInt 4
  let tM := momentQ w s s2 s3 x y (QInt.min qR Ux) (QInt.min qR Uy) d2 d3 d4 d5
  let uM := momentQ w s s2 s3 x y Ax Ay d2 d3 d4 d5
  let vM := momentQ w s s2 s3 x y qR qR d2 d3 d4 d5
  let zM := momentQ w s s2 s3 x y E0x E0y d2 d3 d4 d5
  let chInt := intX2QuadQ x y Ax Ay d3 d4 d5 / qOfInt 2 +
               intX2QuadQ x y E0x E0y d3 d4 d5 + chiC * d3
  let corr := qKappa * (tM - uM - vM + zM) / qOfInt 2 -
              qKappa * qKappa * (chInt + qMix * QInt.abs d2)
  (main + corr) / qLam

/-- Exact mark integral `G_hat(t_m)` at knot `m ∈ 0 .. 20` (`t_m = m * T / 20`). -/
def evalMarkKnotQ (w s s2 s3 : NTree) (m : Nat) : QInt :=
  let tVal : QInt := QInt.red ⟨(m : Int) * 55, 20 * 5176⟩
  let b := qB * (qOfInt 1 - (qOfInt 3) * tVal)
  let cut := (qHi - qR) / b
  let x0 := qLo
  let x1 := -cut
  let x2 := qOfInt 0
  let x3 := cut / qOfInt 2
  let x4 := qHalf / (b - qG)
  let x5 := qHalf / b
  -- Area `∫_0^T H(u) du = (sums[first+q] - sums[first]) * B / (2 * n * unit)`
  let areaSum : Int := s.get 15 (firstC + 220) - s.get 15 firstC
  let areaQ : QInt := QInt.red ⟨areaSum * 768, 2 * nC * unitC * 647⟩
  let mass0 := qHi + (areaQ - qHalf - qT) / b
  let mass := mass0 +
    markSubQ w s s2 s3 x0 x1 b +
    markSubQ w s s2 s3 x1 x2 b +
    markSubQ w s s2 s3 x2 x3 b +
    markSubQ w s s2 s3 x3 x4 b +
    markSubQ w s s2 s3 x4 x5 b
  (qOfInt 3) * mass / qOfInt 4

/-- Exact check `G_hat(t_m) ≥ lam * H(t_m)` at mark knot `m ∈ 0 .. 20`. -/
def checkMarkKnot (w s s2 s3 : NTree) (m : Nat) : Bool :=
  let hKnot : QInt := QInt.red ⟨wAt w (firstC + 11 * m), unitC⟩
  QInt.le (qLam * hKnot) (evalMarkKnotQ w s s2 s3 m)

end RowMemoryBehrend.Cert
