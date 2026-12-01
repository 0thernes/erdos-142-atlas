/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), round 6, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

P1 Theorem 5.4, unnamed corollary (strictness for every n ≥ 45).
The abstract 211-step gap is proved from interval subadditivity of maxCard,
the slope lower bound 10/39 (so each certified floor gains at least 54 over
a block of length 211), and the hypothesis r_3(211) ≤ 43. The 38 slope
inequalities 54 q ≤ p * 211 are decided from the tabulated lines. The
certificate inequalities r_3(n) ≤ (p n + M)/q, and the finite comparison
on 45 ≤ n ≤ 210, remain hypotheses (they are the computer-assisted inputs
already checked in lab/tests/test_certificate_gap.py). No `sorry`.
-/
import Mathlib
import FV142BridgeB

open FV142B

namespace GrokCor54

/-- A certified affine line of slope p/q and intercept M. -/
def LineCert (p q M : ℕ) : Prop :=
  0 < q ∧ 54 * q ≤ p * 211 ∧ ∀ n : ℕ, maxCard 3 n ≤ (p * n + M) / q

/-- The 38 tabulated (p, q, M) rows of the k = 3 ladder, D = 1..38, in order. -/
def ladderLines : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 2),
  (2, 3, 2),
  (1, 2, 3),
  (4, 9, 16),
  (4, 9, 16),
  (4, 9, 16),
  (4, 9, 16),
  (4, 9, 16),
  (2, 5, 12),
  (4, 11, 32),
  (1, 3, 10),
  (56, 177, 632),
  (6, 19, 68),
  (6, 19, 68),
  (6, 19, 68),
  (6, 19, 68),
  (6, 19, 68),
  (6, 19, 68),
  (8, 27, 104),
  (8, 27, 104),
  (8, 27, 104),
  (8, 27, 104),
  (8, 27, 104),
  (8, 27, 104),
  (8, 27, 104),
  (8, 27, 104),
  (2, 7, 30),
  (8, 29, 136),
  (10, 37, 182),
  (10, 37, 182),
  (10, 37, 182),
  (10, 37, 182),
  (10, 37, 182),
  (10, 37, 182),
  (10, 37, 182),
  (10, 37, 182),
  (10, 39, 214),
  (10, 39, 214)]

def lineVal (n : ℕ) : ℕ × ℕ × ℕ → ℕ
  | (p, q, M) => (p * n + M) / q

/-- Translation of an AP-free set down by `M` stays AP-free. -/
theorem free_mono {s t : Set ℕ} {l : ℕ∞} (h : IsAPOfLengthFree s l)
    (hts : t ⊆ s) : IsAPOfLengthFree t l :=
  fun u hu hap => h u (hu.trans hts) hap

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : IsAPOfLengthFree (S : Set ℕ) k) : S.card ≤ maxCard k N :=
  le_csSup (maxCard_bddAbove k N) ⟨S, hS, hf, rfl⟩

theorem free_shift {S : Finset ℕ} {l : ℕ∞} {M : ℕ}
    (hS : IsAPOfLengthFree (S : Set ℕ) l) (hM : ∀ x ∈ S, M < x) :
    IsAPOfLengthFree ((S.image (· - M) : Finset ℕ) : Set ℕ) l := by
  intro t ht hap
  obtain ⟨a, d, hc, he⟩ := hap
  apply hS ((· + M) '' t)
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := ht hy
    rw [Finset.coe_image] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    show x - M + M ∈ (S : Set ℕ)
    rw [Nat.sub_add_cancel (hM x hx).le]
    exact hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · exact (ENat.card_congr (Equiv.Set.image (· + M) t (add_left_injective M))).symm.trans hc
    · rw [he]
      ext y
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, (Nat.add_right_comm _ _ _).symm⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, Nat.add_right_comm _ _ _⟩

/-- Interval subadditivity of r_k = maxCard k. -/
theorem maxCard_subadditive (k M N : ℕ) :
    maxCard k (M + N) ≤ maxCard k M + maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
  have hA : (S.filter (fun x => x ≤ M)).card ≤ maxCard k M := by
    apply card_le_maxCard
    · intro y hy
      simp only [Finset.mem_filter] at hy
      have hyI := Finset.mem_Icc.mp (hS hy.1)
      exact Finset.mem_Icc.mpr ⟨hyI.1, hy.2⟩
    · exact free_mono hf (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hB : (S.filter (fun x => ¬ x ≤ M)).card ≤ maxCard k N := by
    let T := S.filter (fun x => ¬ x ≤ M)
    have hinj : Set.InjOn (fun z : ℕ => z - M) (T : Set ℕ) := by
      intro x hx y hy hxy
      have hx' : M < x :=
        Nat.lt_of_not_le (Finset.mem_filter.mp (show x ∈ T from hx)).2
      have hy' : M < y :=
        Nat.lt_of_not_le (Finset.mem_filter.mp (show y ∈ T from hy)).2
      have hxeq : x = x - M + M := (Nat.sub_add_cancel hx'.le).symm
      have hyeq : y = y - M + M := (Nat.sub_add_cancel hy'.le).symm
      exact hxeq.trans ((congrArg (· + M) hxy).trans hyeq.symm)
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_maxCard
    · intro y hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy
      have hx := Finset.mem_filter.mp hxT
      have hxI := Finset.mem_Icc.mp (hS hx.1)
      have hxlt : M < x := Nat.lt_of_not_le hx.2
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt hxlt)
      · have hxle : x ≤ M + N := hxI.2
        exact Nat.sub_le_iff_le_add.mpr (hxle.trans_eq (Nat.add_comm M N))
    · apply free_shift (free_mono hf (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      intro x hx
      exact Nat.lt_of_not_le (Finset.mem_filter.mp hx).2
  have hsum :
      S.card = (S.filter (fun x => x ≤ M)).card + (S.filter (fun x => ¬ x ≤ M)).card :=
    hsplit.symm
  exact hsum ▸ add_le_add hA hB

/-- A floor-affine bound gains at least `gain` over a block of length `block`. -/
theorem floor_gain {p q offset block gain : ℕ} (hq : 0 < q)
    (slope : gain * q ≤ p * block) (n : ℕ) :
    (p * n + offset) / q + gain ≤ (p * (n + block) + offset) / q := by
  apply (Nat.le_div_iff_mul_le hq).2
  rw [Nat.add_mul, Nat.mul_add]
  have := Nat.div_mul_le_self (p * n + offset) q
  omega

/-- One certified line, together with r_3(211) ≤ 43, gives a gap of 11. -/
theorem row_gap {p q M : ℕ} (h : LineCert p q M)
    (h211 : maxCard 3 211 ≤ 43) (n : ℕ) :
    maxCard 3 (n + 211) + 11 ≤ (p * (n + 211) + M) / q := by
  have upper := maxCard_subadditive 3 n 211
  have lower := floor_gain (offset := M) h.1 h.2.1 n
  have cert := h.2.2 n
  omega

/-- The 13 distinct tabulated (p, q, M) lines (the 38 cutoff rows collapse to these). -/
def ladderFinset : Finset (ℕ × ℕ × ℕ) :=
  {(2, 3, 2), (1, 2, 3), (4, 9, 16), (2, 5, 12), (4, 11, 32),
    (1, 3, 10), (56, 177, 632), (6, 19, 68), (8, 27, 104),
    (2, 7, 30), (8, 29, 136), (10, 37, 182), (10, 39, 214)}

lemma ladderFinset_nonempty : ladderFinset.Nonempty :=
  ⟨(10, 39, 214), by simp [ladderFinset]⟩

lemma lineImage_nonempty (n : ℕ) :
    (ladderFinset.image (lineVal n)).Nonempty :=
  ladderFinset_nonempty.image _

/-- The pointwise minimum E(n) of the tabulated floors. -/
def E (n : ℕ) : ℕ :=
  (ladderFinset.image (lineVal n)).min' (lineImage_nonempty n)

/-- Every tabulated slope meets the 10/39 threshold: 54 q ≤ p * 211. -/
theorem ladder_slopes :
    ∀ p q M, (p, q, M) ∈ ladderFinset → 0 < q ∧ 54 * q ≤ p * 211 := by
  intro p q M h
  simp only [ladderFinset, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by decide, by decide⟩

/-- The computer-assisted hypotheses of the corollary: r_3(211) ≤ 43 and
every tabulated line is a valid upper certificate. -/
def Cor54_hyps : Prop :=
  maxCard 3 211 ≤ 43 ∧
    ∀ p q M, (p, q, M) ∈ ladderFinset → LineCert p q M

/-- Finite comparison covering the window 45 ≤ n ≤ 210. -/
def FiniteStrict45_210 : Prop :=
  ∀ n, 45 ≤ n → n ≤ 210 → maxCard 3 n + 1 ≤ E n

/-- The unnamed corollary after P1 Theorem 5.4: strictness for every n ≥ 45. -/
def Stmt_Cor54_strictness : Prop :=
  ∀ n, 45 ≤ n → maxCard 3 n + 1 ≤ E n

lemma E_le_line (n : ℕ) (row : ℕ × ℕ × ℕ) (hr : row ∈ ladderFinset) :
    E n ≤ lineVal n row :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem (lineVal n) hr)

/-- Under the certificate hypotheses, E(n+211) − r_3(n+211) ≥ 11 for every n. -/
theorem gap11 (h : Cor54_hyps) (n : ℕ) :
    maxCard 3 (n + 211) + 11 ≤ E (n + 211) := by
  obtain ⟨h211, hcert⟩ := h
  apply Finset.le_min'
  intro val hval
  obtain ⟨row, hrow, rfl⟩ := Finset.mem_image.mp hval
  rcases row with ⟨p, q, M⟩
  exact row_gap (hcert p q M hrow) h211 n

/-- The 211-step gap plus the finite window give strictness for every n ≥ 45. -/
theorem cor54_strict (h : Cor54_hyps) (hfin : FiniteStrict45_210) :
    Stmt_Cor54_strictness := by
  intro n hn
  by_cases hle : n ≤ 210
  · exact hfin n hn hle
  · have hgap := gap11 h (n - 211)
    have hlen : n - 211 + 211 = n :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_not_le hle))
    rw [hlen] at hgap
    exact Nat.le_trans (Nat.le_add_right _ 10) hgap

end GrokCor54

#print axioms GrokCor54.maxCard_subadditive
#print axioms GrokCor54.row_gap
#print axioms GrokCor54.ladder_slopes
#print axioms GrokCor54.gap11
#print axioms GrokCor54.cor54_strict
