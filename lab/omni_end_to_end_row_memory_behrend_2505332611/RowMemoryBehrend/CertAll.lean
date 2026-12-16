import RowMemoryBehrend.CertCore
import RowMemoryBehrend.WitnessW
import RowMemoryBehrend.WitnessS
import RowMemoryBehrend.WitnessS2
import RowMemoryBehrend.WitnessS3
import RowMemoryBehrend.WitnessChecks
import RowMemoryBehrend.MarkChecks
import RowMemoryBehrend.Cert00
import RowMemoryBehrend.Cert01
import RowMemoryBehrend.Cert02
import RowMemoryBehrend.Cert03
import RowMemoryBehrend.Cert04
import RowMemoryBehrend.Cert05
import RowMemoryBehrend.Cert06
import RowMemoryBehrend.Cert07
import RowMemoryBehrend.Cert08
import RowMemoryBehrend.Cert09
import RowMemoryBehrend.Cert10
import RowMemoryBehrend.Cert11
import RowMemoryBehrend.Cert12
import RowMemoryBehrend.Cert13
import RowMemoryBehrend.Cert14
import RowMemoryBehrend.Cert15

/-!
# Aggregated Pure-Kernel Certificate Umbrella (`RowMemoryBehrend.CertAll`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Bundles all 22,641 ordinary-node certificates, 32,768 prefix-sum & table/slope/plateau/affine/chi/
S-proxy lockstep certificates, 20 mark-piece linearity certificates, 2 non-grid breakpoint
certificates, 2 S-proxy endpoint certificates, and 21 mark-knot certificates — 100% pure Lean 4
kernel `decide` with ZERO Mathlib imports and ZERO `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RowMemoryBehrend.Cert

/-- Structural induction lemma: `checkRangePow2 d base lo hi f = true` implies `f i = true`
for every `i ∈ [base, base + 2^d) ∩ [lo, hi)`. -/
theorem checkRangePow2_spec :
    ∀ (d base lo hi : Nat) (f : Nat → Bool),
      checkRangePow2 d base lo hi f = true →
      ∀ i, base ≤ i → i < base + (1 <<< d) → lo ≤ i → i < hi → f i = true
  | 0, base, lo, hi, f, h, i, h1, h2, hlo, hhi => by
      have hi_eq : i = base := by
        have hpow : (1 : Nat) <<< 0 = 1 := rfl
        omega
      subst hi_eq
      unfold checkRangePow2 at h
      have hcond : (decide (lo ≤ i) && decide (i < hi)) = true := by
        simp [hlo, hhi]
      simpa [hcond] using h
  | d + 1, base, lo, hi, f, h, i, h1, h2, hlo, hhi => by
      unfold checkRangePow2 at h
      have hsplit : (1 : Nat) <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hboth := Bool.and_eq_true_iff.mp h
      by_cases hlt : i < base + (1 <<< d)
      · have hlo_mid : lo < base + (1 <<< d) := by omega
        have hL : checkRangePow2 d base lo hi f = true := by simpa [hlo_mid] using hboth.1
        exact checkRangePow2_spec d base lo hi f hL i h1 hlt hlo hhi
      · have hmid_hi : base + (1 <<< d) < hi := by omega
        have hR : checkRangePow2 d (base + (1 <<< d)) lo hi f = true := by simpa [hmid_hi] using hboth.2
        exact checkRangePow2_spec d (base + (1 <<< d)) lo hi f hR i (by omega) (by omega) hlo hhi

/-- Every `i ∈ [lo, hi) ⊆ [0, 32768)` satisfies `f i = true` whenever `checkRange lo hi f = true`. -/
theorem checkRange_spec {lo hi : Nat} {f : Nat → Bool}
    (h : checkRange lo hi f = true) {i : Nat} (hlo : lo ≤ i) (hhi : i < hi) (hlt : i < 32768) :
    f i = true :=
  checkRangePow2_spec 15 0 lo hi f h i (Nat.zero_le i) hlt hlo hhi

/-- Every ordinary grid node `0 ≤ i ≤ 22640` satisfies `checkOrdNode wTree sTree i = true`. -/
theorem cert_ord_all (i : Nat) (hi : i ≤ firstC) :
    checkOrdNode wTree sTree i = true := by
  have hlt : i < 32768 := by unfold firstC at hi; omega
  by_cases h0 : i < 1415
  · exact checkRange_spec cert_ord_00 (Nat.zero_le i) h0 hlt
  by_cases h1 : i < 2830
  · exact checkRange_spec cert_ord_01 (by omega) h1 hlt
  by_cases h2 : i < 4245
  · exact checkRange_spec cert_ord_02 (by omega) h2 hlt
  by_cases h3 : i < 5660
  · exact checkRange_spec cert_ord_03 (by omega) h3 hlt
  by_cases h4 : i < 7075
  · exact checkRange_spec cert_ord_04 (by omega) h4 hlt
  by_cases h5 : i < 8490
  · exact checkRange_spec cert_ord_05 (by omega) h5 hlt
  by_cases h6 : i < 9905
  · exact checkRange_spec cert_ord_06 (by omega) h6 hlt
  by_cases h7 : i < 11320
  · exact checkRange_spec cert_ord_07 (by omega) h7 hlt
  by_cases h8 : i < 12735
  · exact checkRange_spec cert_ord_08 (by omega) h8 hlt
  by_cases h9 : i < 14150
  · exact checkRange_spec cert_ord_09 (by omega) h9 hlt
  by_cases h10 : i < 15565
  · exact checkRange_spec cert_ord_10 (by omega) h10 hlt
  by_cases h11 : i < 16980
  · exact checkRange_spec cert_ord_11 (by omega) h11 hlt
  by_cases h12 : i < 18395
  · exact checkRange_spec cert_ord_12 (by omega) h12 hlt
  by_cases h13 : i < 19810
  · exact checkRange_spec cert_ord_13 (by omega) h13 hlt
  by_cases h14 : i < 21225
  · exact checkRange_spec cert_ord_14 (by omega) h14 hlt
  · exact checkRange_spec cert_ord_15 (by omega) (by unfold firstC at hi; omega) hlt

/-- Every mark knot `0 ≤ m ≤ 20` satisfies `checkMarkKnot wTree sTree s2Tree s3Tree m = true`. -/
theorem cert_mark_knots_all (m : Nat) (hm : m ≤ 20) :
    checkMarkKnot wTree sTree s2Tree s3Tree m = true := by
  have hlt : m < 32768 := by omega
  by_cases h1 : m < 7
  · exact checkRange_spec cert_mark_knots_0_6 (Nat.zero_le m) h1 hlt
  by_cases h2 : m < 14
  · exact checkRange_spec cert_mark_knots_7_13 (by omega) h2 hlt
  · exact checkRange_spec cert_mark_knots_14_20 (by omega) (by omega) hlt

/-- Structural induction lemma for `checkAdjTree`: extracts `t.leftmost = t.get d 0` AND
`f (base + i) (t.get d i) (if i + 1 < 2^d then t.get d (i + 1) else nextV) = true` for all `i < 2^d`. -/
theorem checkAdjTree_spec (f : Nat → Int → Int → Bool) :
    ∀ (d base : Nat) (t : NTree) (nextV : Int),
      checkAdjTree f d base t nextV = true →
      t.leftmost = t.get d 0 ∧
      ∀ i, i < (1 <<< d) →
        f (base + i) (t.get d i) (if i + 1 < (1 <<< d) then t.get d (i + 1) else nextV) = true
  | 0, base, .leaf u, nextV, h => by
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by have : (1 : Nat) <<< 0 = 1 := rfl; omega
      subst hi0
      have hnot : ¬ (0 + 1 < (1 : Nat) <<< 0) := by decide
      simpa [checkAdjTree, NTree.get, hnot] using h
  | 0, _, .node _ _, _, h => by simp [checkAdjTree] at h
  | d + 1, _, .leaf _, _, h => by simp [checkAdjTree] at h
  | d + 1, base, .node l r, nextV, h => by
      unfold checkAdjTree at h
      have hboth := Bool.and_eq_true_iff.mp h
      have ⟨hll, hL⟩ := checkAdjTree_spec f d base l r.leftmost hboth.1
      have ⟨hrl, hR⟩ := checkAdjTree_spec f d (base + (1 <<< d)) r nextV hboth.2
      have hpow : (1 : Nat) <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hpos : 0 < (1 : Nat) <<< d := by simp [Nat.shiftLeft_eq]; exact Nat.pow_pos (by omega)
      refine ⟨by simpa [NTree.leftmost, NTree.get, hpos] using hll, fun i hi => ?_⟩
      by_cases hlt : i < (1 <<< d)
      · have hgi : (NTree.node l r).get (d + 1) i = l.get d i := by simp [NTree.get, hlt]
        have hspec := hL i hlt
        rw [hgi]
        by_cases hlt1 : i + 1 < (1 <<< d)
        · have hgi1 : (NTree.node l r).get (d + 1) (i + 1) = l.get d (i + 1) := by simp [NTree.get, hlt1]
          have hlt2 : i + 1 < (1 <<< (d + 1)) := by omega
          simpa [hlt1, hlt2, hgi1] using hspec
        · have hi_eq : i + 1 = (1 <<< d) := by omega
          have hgi1 : (NTree.node l r).get (d + 1) (i + 1) = r.get d 0 := by
            simp [NTree.get, hi_eq]
          have hlt2 : i + 1 < (1 <<< (d + 1)) := by omega
          simpa [hlt1, hlt2, hgi1, hrl] using hspec
      · have hj : i - (1 <<< d) < (1 <<< d) := by omega
        have hgi : (NTree.node l r).get (d + 1) i = r.get d (i - (1 <<< d)) := by simp [NTree.get, hlt]
        have hspec := hR (i - (1 <<< d)) hj
        have hidx : base + (1 <<< d) + (i - (1 <<< d)) = base + i := by omega
        rw [hidx] at hspec
        rw [hgi]
        by_cases hlt2 : i + 1 < (1 <<< (d + 1))
        · have hnot1 : ¬ (i + 1 < (1 <<< d)) := by omega
          have hj1 : i - (1 <<< d) + 1 < (1 <<< d) := by omega
          have hsub : i + 1 - (1 <<< d) = i - (1 <<< d) + 1 := by omega
          have hgi1 : (NTree.node l r).get (d + 1) (i + 1) = r.get d (i - (1 <<< d) + 1) := by
            simp [NTree.get, hnot1, hsub]
          simpa [hlt2, hj1, hgi1] using hspec
        · have hj1 : ¬ (i - (1 <<< d) + 1 < (1 <<< d)) := by omega
          simpa [hlt2, hj1] using hspec

/-- Structural induction lemma for `checkPrefixTree`: extracts all 3 prefix-sum recurrences
for every `i + 1 < 32768`. -/
theorem checkPrefixTree_spec :
    ∀ (d base : Nat) (wt st s2t s3t : NTree) (v sN s2N s3N : Int),
      checkPrefixTree d base wt st s2t s3t v sN s2N s3N = true →
      wt.leftmost = wt.get d 0 ∧ st.leftmost = st.get d 0 ∧
      s2t.leftmost = s2t.get d 0 ∧ s3t.leftmost = s3t.get d 0 ∧
      ∀ i, i < (1 <<< d) → base + i + 1 < lastC →
        let u := wt.get d i
        let w1 := if i + 1 < (1 <<< d) then wt.get d (i + 1) else v
        let si := st.get d i
        let s1 := if i + 1 < (1 <<< d) then st.get d (i + 1) else sN
        let s2i := s2t.get d i
        let s21 := if i + 1 < (1 <<< d) then s2t.get d (i + 1) else s2N
        let s3i := s3t.get d i
        let s31 := if i + 1 < (1 <<< d) then s3t.get d (i + 1) else s3N
        s1 = si + u + w1 ∧
        s21 = s2i + 3 * si + 2 * u + w1 ∧
        s31 = s3i + 4 * s2i + 6 * si + 3 * u + w1
  | 0, base, .leaf u, .leaf si, .leaf s2i, .leaf s3i, v, sN, s2N, s3N, h => by
      refine ⟨rfl, rfl, rfl, rfl, fun i hi hlast => ?_⟩
      have hi0 : i = 0 := by have : (1 : Nat) <<< 0 = 1 := rfl; omega
      subst hi0
      unfold checkPrefixTree at h
      have hlast' : base + 1 < lastC := by omega
      simp only [hlast', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      have hnot : ¬ (0 + 1 < (1 : Nat) <<< 0) := by decide
      simpa [NTree.get, hnot] using ⟨h.1.1, h.1.2, h.2⟩
  | 0, _, .node _ _, _, _, _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | 0, _, .leaf _, .node _ _, _, _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | 0, _, .leaf _, .leaf _, .node _ _, _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | 0, _, .leaf _, .leaf _, .leaf _, .node _ _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | d + 1, _, .leaf _, _, _, _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | d + 1, _, .node _ _, .leaf _, _, _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | d + 1, _, .node _ _, .node _ _, .leaf _, _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | d + 1, _, .node _ _, .node _ _, .node _ _, .leaf _, _, _, _, _, h => by simp [checkPrefixTree] at h
  | d + 1, base, .node wl wr, .node sl sr, .node s2l s2r, .node s3l s3r, v, sN, s2N, s3N, h => by
      unfold checkPrefixTree at h
      have hboth := Bool.and_eq_true_iff.mp h
      have ⟨hwl, hsl, hs2l, hs3l, hL⟩ := checkPrefixTree_spec d base wl sl s2l s3l wr.leftmost sr.leftmost s2r.leftmost s3r.leftmost hboth.1
      have ⟨hwr, hsr, hs2r, hs3r, hR⟩ := checkPrefixTree_spec d (base + (1 <<< d)) wr sr s2r s3r v sN s2N s3N hboth.2
      have hpow : (1 : Nat) <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hpos : 0 < (1 : Nat) <<< d := by simp [Nat.shiftLeft_eq]; exact Nat.pow_pos (by omega)
      refine ⟨by simpa [NTree.leftmost, NTree.get, hpos] using hwl,
              by simpa [NTree.leftmost, NTree.get, hpos] using hsl,
              by simpa [NTree.leftmost, NTree.get, hpos] using hs2l,
              by simpa [NTree.leftmost, NTree.get, hpos] using hs3l, fun i hi hlast => ?_⟩
      by_cases hlt : i < (1 <<< d)
      · have hspec := hL i hlt hlast
        by_cases hlt1 : i + 1 < (1 <<< d)
        · have hlt2 : i + 1 < (1 <<< (d + 1)) := by omega
          simpa [NTree.get, hlt, hlt1, hlt2] using hspec
        · have hi_eq : i + 1 = (1 <<< d) := by omega
          have hlt2 : i + 1 < (1 <<< (d + 1)) := by omega
          have hless : (1 <<< d) < (1 <<< (d + 1)) := by omega
          simpa [NTree.get, hlt, hlt1, hlt2, hless, hi_eq, hwr, hsr, hs2r, hs3r] using hspec
      · have hj : i - (1 <<< d) < (1 <<< d) := by omega
        have hlast' : base + (1 <<< d) + (i - (1 <<< d)) + 1 < lastC := by omega
        have hspec := hR (i - (1 <<< d)) hj hlast'
        by_cases hlt2 : i + 1 < (1 <<< (d + 1))
        · have hnot1 : ¬ (i + 1 < (1 <<< d)) := by omega
          have hj1 : i - (1 <<< d) + 1 < (1 <<< d) := by omega
          have hsub : i + 1 - (1 <<< d) = i - (1 <<< d) + 1 := by omega
          simpa [NTree.get, hlt, hnot1, hlt2, hj1, hsub] using hspec
        · have hj1 : ¬ (i - (1 <<< d) + 1 < (1 <<< d)) := by omega
          simpa [NTree.get, hlt, hlt2, hj1] using hspec

/-- Extracted pointwise witness row certificate for every `i < 32768`. -/
theorem cert_w_row_all (i : Nat) (hi : i < lastC) :
    checkWRow i (wAt wTree i) (wAt wTree (i + 1)) = true := by
  have h := (checkAdjTree_spec checkWRow 15 0 wTree unitC cert_w_all_lockstep).2 i hi
  simp only [Nat.zero_add] at h
  unfold wAt
  have hpow : (1 : Nat) <<< 15 = lastC := rfl
  rw [if_pos hi]
  by_cases hi1 : i + 1 < lastC
  · simpa [hpow, hi1] using h
  · simpa [hpow, hi1] using h

/-- Extracted pointwise prefix-sum recurrences for every `i + 1 < 32768`. -/
theorem cert_prefix_all (i : Nat) (hi : i + 1 < lastC) :
    let u := wAt wTree i
    let v := wAt wTree (i + 1)
    sTree.get 15 (i + 1) = sTree.get 15 i + u + v ∧
    s2Tree.get 15 (i + 1) = s2Tree.get 15 i + 3 * sTree.get 15 i + 2 * u + v ∧
    s3Tree.get 15 (i + 1) = s3Tree.get 15 i + 4 * s2Tree.get 15 i + 6 * sTree.get 15 i + 3 * u + v := by
  have hi0 : i < lastC := by unfold lastC at hi ⊢; omega
  have h := (checkPrefixTree_spec 15 0 wTree sTree s2Tree s3Tree unitC 0 0 0 cert_prefix_all_lockstep).2.2.2.2 i hi0 (by omega)
  have hpow : (1 : Nat) <<< 15 = lastC := rfl
  unfold wAt
  simpa [hpow, hi, hi0] using h

end RowMemoryBehrend.Cert
