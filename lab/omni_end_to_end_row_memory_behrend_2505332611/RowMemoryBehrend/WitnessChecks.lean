import RowMemoryBehrend.CertCore
import RowMemoryBehrend.WitnessW
import RowMemoryBehrend.WitnessS
import RowMemoryBehrend.WitnessS2
import RowMemoryBehrend.WitnessS3

/-!
# Pure-Kernel O(N) Lockstep Witness Certificates (`RowMemoryBehrend.WitnessChecks`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Verifies all `32,768` prefix-sum recurrences `(w, s, s2, s3)`, all `32,768` global/slope/plateau
bounds, all `3,951` affine-slope cells on `[A_lo, A_hi]`, all `373` chi-box cells on `[Ac_lo, Ac_hi]`,
and all `670` S-proxy grid breakpoints in linear O(N) tree walks via pure Lean 4 kernel `decide`
(ZERO Mathlib imports, ZERO `native_decide`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace RowMemoryBehrend.Cert

/-- Leftmost leaf of an `NTree` (equals `t.get d 0` on full depth-`d` trees). -/
def NTree.leftmost : NTree → Int
  | .leaf v => v
  | .node l _ => l.leftmost

/-- Linear O(N) adjacent-leaf walk over a full depth-`d` `NTree`, passing `(base + i, w[i], w[i+1])`. -/
def checkAdjTree (f : Nat → Int → Int → Bool) : Nat → Nat → NTree → Int → Bool
  | 0, base, .leaf u, nextV => f base u nextV
  | d + 1, base, .node l r, nextV =>
      checkAdjTree f d base l r.leftmost &&
      checkAdjTree f d (base + (1 <<< d)) r nextV
  | _, _, _, _ => false

/-- Linear O(N) 4-tree lockstep prefix-sum recurrence walk over `(w, s, s2, s3)`. -/
def checkPrefixTree :
    Nat → Nat → NTree → NTree → NTree → NTree → Int → Int → Int → Int → Bool
  | 0, base, .leaf u, .leaf si, .leaf s2i, .leaf s3i, v, sNext, s2Next, s3Next =>
      if base + 1 < lastC then
        decide (sNext = si + u + v) &&
        decide (s2Next = s2i + 3 * si + 2 * u + v) &&
        decide (s3Next = s3i + 4 * s2i + 6 * si + 3 * u + v)
      else true
  | d + 1, base, .node wl wr, .node sl sr, .node s2l s2r, .node s3l s3r, v, sN, s2N, s3N =>
      checkPrefixTree d base wl sl s2l s3l wr.leftmost sr.leftmost s2r.leftmost s3r.leftmost &&
      checkPrefixTree d (base + (1 <<< d)) wr sr s2r s3r v sN s2N s3N
  | _, _, _, _, _, _, _, _, _, _ => false

/-- Combined cell check for `(i, u = w[i], v = w[i+1])` covering table, affine, chi, and S-proxy. -/
def checkWRow (i : Nat) (u v : Int) : Bool :=
  let diff := v - u
  decide (3 * unitC ≤ 20 * u) &&
  decide (u ≤ unitC) &&
  decide (-3 * unitC ≤ 1000 * nC * diff) &&
  decide (100 * nC * diff ≤ 108 * unitC) &&
  (if 18432 ≤ i then decide (4 * unitC ≤ 5 * u) else true) &&
  (if 22860 ≤ i then decide (u = unitC) else true) &&
  (if 2395 ≤ i && i < 6346 then
      decide (100 * u ≤ 42 * unitC) &&
      decide (100 * nC * nC * diff ≤ (130 * nC + 85 * ((i : Int) - 12288)) * unitC)
    else true) &&
  (if 2374 ≤ i && i < 2747 then decide (100 * u ≤ 26 * unitC) else true) &&
  (if 5104 ≤ i && i < 5774 then
      let uK : Int := (i : Int) - 4096
      let val : Int := SP_w * u + SP_0 + SP_1 * uK + SP_2 * uK * uK
      decide (-SP_tol ≤ val && val ≤ SP_tol)
    else true)

theorem cert_prefix_base :
    sTree.get 15 0 = 0 ∧ s2Tree.get 15 0 = 0 ∧ s3Tree.get 15 0 = 0 := by decide

theorem cert_w_all_lockstep :
    checkAdjTree checkWRow 15 0 wTree unitC = true := by decide

theorem cert_prefix_all_lockstep :
    checkPrefixTree 15 0 wTree sTree s2Tree s3Tree unitC 0 0 0 = true := by decide

end RowMemoryBehrend.Cert
