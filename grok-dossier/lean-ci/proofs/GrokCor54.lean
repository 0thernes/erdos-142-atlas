/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), round 6, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

P1 Theorem 5.4, unnamed corollary (strictness for every n ≥ 45).
The abstract 211-step gap is proved from interval subadditivity of maxCard,
the slope lower bound 10/39 (so each certified floor gains at least 54 over
a block of length 211), and the hypothesis r_3(211) ≤ 43. The 38 slope
inequalities 54 q ≤ p * 211 are decided from the tabulated lines. Round 7
adds a kernel checker for the line-certificate *arithmetic*: the envelope
values E(44)=16, E(45)=17, E(211)=59, the claimed r_3 table (copied from
the committed OEIS A003002 file opus-dossier/data/b003002.txt) satisfies
every tabulated line on 0 ≤ n ≤ 211 and the strict window 45 ≤ n ≤ 210,
and a pointwise card bound implies LineCert. Agreement of the claimed table
with maxCard 3 is now a kernel theorem for every 0 ≤ n ≤ 15 (a free witness
and a `decide` sweep of every (r₃(n)+1)-subset of [n]). The bound
r_3(211) ≤ 43 and the infinite tail of each line remain hypotheses
(computer-assisted inputs already checked in lab/tests/test_certificate_gap.py).
No `sorry`.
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


/-- A pointwise bound on every AP-free set of {1, …, N} yields a maxCard bound. -/
theorem maxCard_le_of_card_bound {k N t : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      IsAPOfLengthFree (S : Set ℕ) k → S.card ≤ t) :
    maxCard k N ≤ t := by
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  exact h S hS hf

/-- A pointwise bound on every AP-free set yields the LineCert inequality. -/
theorem lineCert_of_card_bound {p q M : ℕ} (hq : 0 < q)
    (hslope : 54 * q ≤ p * 211)
    (hbound : ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n →
      IsAPOfLengthFree (S : Set ℕ) 3 → S.card * q ≤ p * n + M) :
    LineCert p q M := by
  refine ⟨hq, hslope, fun n => ?_⟩
  apply maxCard_le_of_card_bound
  intro S hS hf
  exact (Nat.le_div_iff_mul_le hq).2 (hbound n S hS hf)

/-- Every tabulated line already has a positive denominator and meets the 10/39 slope. -/
theorem lineCert_of_ineq {p q M : ℕ} (hrow : (p, q, M) ∈ ladderFinset)
    (hineq : ∀ n : ℕ, maxCard 3 n ≤ (p * n + M) / q) :
    LineCert p q M :=
  let ⟨hq, hslope⟩ := ladder_slopes p q M hrow
  ⟨hq, hslope, hineq⟩

/-- Computable envelope values used by the corollary. -/
theorem E_44 : E 44 = 16 := by decide
theorem E_45 : E 45 = 17 := by decide
theorem E_211 : E 211 = 59 := by decide

/-- Claimed r₃ values for n = 0, …, 211, copied from the committed OEIS A003002
table `opus-dossier/data/b003002.txt`. This is a *claimed* table: agreement with
`maxCard 3` is a hypothesis, not a theorem. A CI check (see
`grok-dossier/certs/check_r3_claim.py`) requires the two lists to stay in sync. -/
def r3Claim : List ℕ :=
  [
    0, 1, 2, 2, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8,
    8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 12, 12,
    13, 13, 13, 13, 14, 14, 14, 14, 15, 16, 16, 16, 16, 16, 16, 16,
    16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20,
    20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22,
    22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 26,
    26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 29,
    29, 29, 30, 30, 30, 30, 30, 30, 30, 31, 32, 32, 32, 32, 32, 32,
    32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33,
    33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36,
    36, 36, 36, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 40, 40,
    40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40,
    40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42,
    42, 43, 43, 43
  ]

def r3ClaimAt (n : ℕ) : ℕ := r3Claim.getD n 0

set_option maxRecDepth 4096 in
theorem r3Claim_211 : r3ClaimAt 211 = 43 := by decide
set_option maxRecDepth 4096 in
theorem r3Claim_1 : r3ClaimAt 1 = 1 := by decide
set_option maxRecDepth 4096 in
theorem r3Claim_44 : r3ClaimAt 44 = 16 := by decide
set_option maxRecDepth 4096 in
theorem r3Claim_45 : r3ClaimAt 45 = 16 := by decide

/-- Recursively check one line against the claimed table on 0, …, bound. -/
def prefixOK (p q M : ℕ) : ℕ → Bool
  | 0 => decide (r3ClaimAt 0 ≤ lineVal 0 (p, q, M))
  | n + 1 =>
      decide (r3ClaimAt (n + 1) ≤ lineVal (n + 1) (p, q, M)) && prefixOK p q M n

theorem prefixOK_spec {p q M bound : ℕ} (h : prefixOK p q M bound = true) :
    ∀ n, n ≤ bound → r3ClaimAt n ≤ lineVal n (p, q, M) := by
  induction bound with
  | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      exact of_decide_eq_true h
  | succ b ih =>
      intro n hn
      simp [prefixOK, Bool.and_eq_true] at h
      rcases (Nat.le_succ_iff.mp hn) with hle | rfl
      · exact ih h.2 n hle
      · exact h.1

section PrefixCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- Kernel evaluation of the 13 times 212 arithmetic comparisons for each tabulated line. -/
theorem prefixOK_211 {p q M : ℕ} (hrow : (p, q, M) ∈ ladderFinset) :
    prefixOK p q M 211 = true := by
  simp only [ladderFinset, Finset.mem_insert, Finset.mem_singleton] at hrow
  rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    decide

end PrefixCheck

/-- Kernel check: every tabulated line lies above the claimed table on 0 ≤ n ≤ 211. -/
theorem lines_hold_on_claim {p q M : ℕ} (hrow : (p, q, M) ∈ ladderFinset)
    {n : ℕ} (hn : n ≤ 211) : r3ClaimAt n ≤ (p * n + M) / q := by
  simpa [lineVal] using prefixOK_spec (prefixOK_211 hrow) n hn

/-- Recursively check the strict window up to `bound`. -/
def windowOK : ℕ → Bool
  | 0 => true
  | n + 1 =>
      if 45 ≤ n + 1 then
        if n + 1 ≤ 210 then
          decide (r3ClaimAt (n + 1) + 1 ≤ E (n + 1)) && windowOK n
        else windowOK n
      else windowOK n

section WindowCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem windowOK_210 : windowOK 210 = true := by decide

end WindowCheck

theorem windowOK_spec {bound : ℕ} (h : windowOK bound = true) :
    ∀ n, 45 ≤ n → n ≤ bound → n ≤ 210 → r3ClaimAt n + 1 ≤ E n := by
  induction bound with
  | zero =>
      intro n h45 hn _
      exact (Nat.not_succ_le_zero 44 (h45.trans hn)).elim
  | succ b ih =>
      intro n h45 hn h210
      rw [windowOK] at h
      split_ifs at h with hlo hhi
      · rw [Bool.and_eq_true] at h
        rcases (Nat.le_succ_iff.mp hn) with hle | rfl
        · exact ih h.2 n h45 hle h210
        · exact of_decide_eq_true h.1
      · rcases (Nat.le_succ_iff.mp hn) with hle | rfl
        · exact ih h n h45 hle h210
        · exact (hhi h210).elim
      · exact ih h n h45 (by omega) h210

/-- Kernel check: the claimed table is strictly below E on the 45..210 window. -/
theorem window_holds_on_claim {n : ℕ} (h45 : 45 ≤ n) (h210 : n ≤ 210) :
    r3ClaimAt n + 1 ≤ E n :=
  windowOK_spec windowOK_210 n h45 h210 h210

/-- The finite-window hypothesis follows from agreement of maxCard with the claimed table. -/
theorem finiteStrict_of_claim
    (h : ∀ n, 45 ≤ n → n ≤ 210 → maxCard 3 n = r3ClaimAt n) :
    FiniteStrict45_210 := by
  intro n hn45 hn210
  rw [h n hn45 hn210]
  exact window_holds_on_claim hn45 hn210

/-- On 0 ≤ n ≤ 211, each tabulated line bounds maxCard once the claimed table is accurate. -/
theorem lines_prefix_of_claim
    (h : ∀ n, n ≤ 211 → maxCard 3 n = r3ClaimAt n)
    {p q M : ℕ} (hrow : (p, q, M) ∈ ladderFinset) :
    ∀ n, n ≤ 211 → maxCard 3 n ≤ (p * n + M) / q := by
  intro n hn
  rw [h n hn]
  exact lines_hold_on_claim hrow hn

/-- The block-length hypothesis r₃(211) ≤ 43 follows from agreement at n = 211. -/
theorem r3_211_le_43_of_claim (h : maxCard 3 211 = r3ClaimAt 211) :
    maxCard 3 211 ≤ 43 := by
  rw [h, r3Claim_211]


/-- A 3-term arithmetic progression inside a finite set, written with a bounded
existential so the predicate is decidable (all quantifiers range over `S`). -/
def Has3APFin (S : Finset ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ∃ c ∈ S, a + c = 2 * b

instance {S : Finset ℕ} : Decidable (Has3APFin S) := by
  dsimp [Has3APFin]
  infer_instance

lemma has3APFin_of_ap {S : Finset ℕ} {t : Set ℕ}
    (ht : t ⊆ (S : Set ℕ)) (hAP : IsAPOfLength t 3) : Has3APFin S := by
  rcases hAP with ⟨a, d, hcard, hset⟩
  have mem : ∀ n : ℕ, n < 3 → a + n • d ∈ t := by
    intro n hn
    have : a + n • d ∈ {a + m • d | (m : ℕ) (_ : m < (3 : ℕ∞))} :=
      ⟨n, by exact_mod_cast hn, rfl⟩
    simpa [hset] using this
  have hdpos : 0 < d := by
    refine Nat.pos_of_ne_zero ?_
    intro hd0
    have : t = {a} := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ {a + n • d | (n : ℕ) (_ : n < (3 : ℕ∞))} := by
          simpa [hset] using hx
        rcases hx' with ⟨n, _, rfl⟩
        simp [hd0]
      · intro hx
        simp only [Set.mem_singleton_iff] at hx
        subst hx
        simpa [hd0] using mem 0 (by decide)
    have h1 : ENat.card t = 1 := by simp [this]
    exact (by decide : ¬ (1 : ℕ∞) = 3) (h1.symm.trans hcard)
  have ha : a ∈ (S : Set ℕ) := ht (by simpa using mem 0 (by decide))
  have hb : a + d ∈ (S : Set ℕ) := ht (by simpa [one_nsmul] using mem 1 (by decide))
  have hc : a + 2 * d ∈ (S : Set ℕ) := ht (by simpa [two_nsmul] using mem 2 (by decide))
  refine ⟨a, by exact_mod_cast ha, a + d, by exact_mod_cast hb, Nat.lt_add_of_pos_right hdpos,
    a + 2 * d, by exact_mod_cast hc, ?_⟩
  ring

lemma not_free_of_has3APFin {S : Finset ℕ} (h : Has3APFin S) :
    ¬ IsAPOfLengthFree (S : Set ℕ) 3 := by
  intro hf
  rcases h with ⟨a, ha, b, hb, hab, c, hc, heq⟩
  let d := b - a
  have hd : a + d = b := Nat.add_sub_of_le (le_of_lt hab)
  have hc' : a + 2 * d = c := by
    dsimp [d]
    omega
  let t : Set ℕ := {a, b, c}
  have ht : t ⊆ (S : Set ℕ) := by
    intro x hx
    simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have hdistinct : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    have hab' : a ≠ b := ne_of_lt hab
    have hbc : b ≠ c := by
      intro hbc
      -- c = 2b - a and b = c ⇒ a = b
      have : a + c = 2 * b := heq
      omega
    have hac : a ≠ c := by
      intro hac
      have : a + c = 2 * b := heq
      omega
    exact ⟨hab', hbc, hac⟩
  have hcard : ENat.card t = 3 := by
    simp [t, hdistinct.1, hdistinct.2.1, hdistinct.2.2]
  have hset : t = {a + n • d | (n : ℕ) (_ : n < (3 : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · refine ⟨1, by simp, ?_⟩
        simp [d, hd]
      · refine ⟨2, by decide, ?_⟩
        simp [two_nsmul, hc']
    · intro hx
      rcases hx with ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      interval_cases n <;> simp [t, hd, two_nsmul, hc']
  have hAP : IsAPOfLength t 3 := ⟨a, d, hcard, hset⟩
  have : (3 : ℕ∞) ≤ 1 := hf t ht hAP
  exact (not_le.mpr (by decide : (1 : ℕ∞) < 3)) this

lemma free_of_not_has3APFin {S : Finset ℕ} (h : ¬ Has3APFin S) :
    IsAPOfLengthFree (S : Set ℕ) 3 := by
  intro t ht hAP
  exact (h (has3APFin_of_ap ht hAP)).elim

lemma free_subset {S T : Finset ℕ} (hTS : T ⊆ S)
    (hf : IsAPOfLengthFree (S : Set ℕ) 3) : IsAPOfLengthFree (T : Set ℕ) 3 := by
  intro U hU hAP
  exact hf U (hU.trans (by intro x hx; exact hTS (by exact_mod_cast hx))) hAP

/-- `maxCard 3 N = t` if a free `t`-set exists and every `(t+1)`-set in `[N]` has a 3-AP. -/
theorem maxCard3_eq {N t : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ Has3APFin S) (hcard : S.card = t)
    (hub : ∀ T ∈ (Finset.Icc 1 N).powersetCard (t + 1), Has3APFin T) :
    maxCard 3 N = t := by
  apply le_antisymm
  · apply maxCard_le_of_card_bound
    intro T hT hf
    by_contra hlen
    have hlt : t + 1 ≤ T.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlen)
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hlt
    have hUpow : U ∈ (Finset.Icc 1 N).powersetCard (t + 1) := by
      exact Finset.mem_powersetCard.2 ⟨hUsub.trans hT, hUcard⟩
    have hAP : Has3APFin U := hub U hUpow
    have hUfree : IsAPOfLengthFree (U : Set ℕ) 3 := free_subset hUsub hf
    exact not_free_of_has3APFin hAP hUfree
  · have := card_le_maxCard (S := S) hS (free_of_not_has3APFin hfree)
    simpa [hcard] using this

section TableEq
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem maxCard3_eq_0 : maxCard 3 0 = r3ClaimAt 0 :=
  maxCard3_eq (S := (∅ : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_1 : maxCard 3 1 = r3ClaimAt 1 :=
  maxCard3_eq (S := ({1} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_2 : maxCard 3 2 = r3ClaimAt 2 :=
  maxCard3_eq (S := ({1, 2} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_3 : maxCard 3 3 = r3ClaimAt 3 :=
  maxCard3_eq (S := ({1, 2} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_4 : maxCard 3 4 = r3ClaimAt 4 :=
  maxCard3_eq (S := ({1, 2, 4} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_5 : maxCard 3 5 = r3ClaimAt 5 :=
  maxCard3_eq (S := ({1, 2, 4, 5} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_6 : maxCard 3 6 = r3ClaimAt 6 :=
  maxCard3_eq (S := ({1, 2, 4, 5} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_7 : maxCard 3 7 = r3ClaimAt 7 :=
  maxCard3_eq (S := ({1, 2, 4, 5} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_8 : maxCard 3 8 = r3ClaimAt 8 :=
  maxCard3_eq (S := ({1, 2, 4, 5} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_9 : maxCard 3 9 = r3ClaimAt 9 :=
  maxCard3_eq (S := ({1, 2, 4, 8, 9} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_10 : maxCard 3 10 = r3ClaimAt 10 :=
  maxCard3_eq (S := ({1, 2, 4, 5, 10} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_11 : maxCard 3 11 = r3ClaimAt 11 :=
  maxCard3_eq (S := ({1, 2, 4, 5, 10, 11} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_12 : maxCard 3 12 = r3ClaimAt 12 :=
  maxCard3_eq (S := ({1, 2, 4, 5, 10, 11} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_13 : maxCard 3 13 = r3ClaimAt 13 :=
  maxCard3_eq (S := ({1, 2, 4, 5, 10, 11, 13} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_14 : maxCard 3 14 = r3ClaimAt 14 :=
  maxCard3_eq (S := ({1, 2, 4, 5, 10, 11, 13, 14} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem maxCard3_eq_15 : maxCard 3 15 = r3ClaimAt 15 :=
  maxCard3_eq (S := ({1, 2, 4, 5, 10, 11, 13, 14} : Finset ℕ)) (by decide) (by decide) (by decide) (by decide)

theorem r3Claim_eq_maxCard_le_15 {n : ℕ} (hn : n ≤ 15) :
    maxCard 3 n = r3ClaimAt n := by
  interval_cases n <;> first
    | exact maxCard3_eq_0
    | exact maxCard3_eq_1
    | exact maxCard3_eq_2
    | exact maxCard3_eq_3
    | exact maxCard3_eq_4
    | exact maxCard3_eq_5
    | exact maxCard3_eq_6
    | exact maxCard3_eq_7
    | exact maxCard3_eq_8
    | exact maxCard3_eq_9
    | exact maxCard3_eq_10
    | exact maxCard3_eq_11
    | exact maxCard3_eq_12
    | exact maxCard3_eq_13
    | exact maxCard3_eq_14
    | exact maxCard3_eq_15

end TableEq

end GrokCor54

#print axioms GrokCor54.maxCard3_eq
#print axioms GrokCor54.r3Claim_eq_maxCard_le_15


#print axioms GrokCor54.maxCard_subadditive
#print axioms GrokCor54.row_gap
#print axioms GrokCor54.ladder_slopes
#print axioms GrokCor54.gap11
#print axioms GrokCor54.cor54_strict
#print axioms GrokCor54.lineCert_of_card_bound
#print axioms GrokCor54.E_211
#print axioms GrokCor54.lines_hold_on_claim
#print axioms GrokCor54.window_holds_on_claim
#print axioms GrokCor54.finiteStrict_of_claim
#print axioms GrokCor54.r3_211_le_43_of_claim
