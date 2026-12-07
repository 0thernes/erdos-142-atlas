-- SPDX-License-Identifier: Apache-2.0
import Lasserre3H4Final

/-!
# Degree-6 Critical-Diagonal Localizing Lasserre Barrier on `H_4(N)`:
  `L_3^{loc+}(H_4(N)) ≥ N / 17` for ALL `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

Directly crosses the sub-Krawtchouk critical diagonal `k = t + 1 = 4, t = 3` (where the
Krawtchouk–Lasserre wall of `KrawtchoukLocalizingHypergraphs.lean` stops at `k = 2t = 6`)
by proving that the EXACT Order-3 witness `muL3H4 N` (`D17 = 193,100,552`, objective `N / 17`)
of `Lasserre3H4Final` simultaneously satisfies:
1. Full Order-3 moment PSD `M_3(muL3H4 N) ⪰ 0` (`FeasibleL3H4 N D17 (muL3H4 N)`), AND
2. EVERY Order-2 4-AP localizing matrix `M_2((3 - x_{a_0} - x_{a_1} - x_{a_2} - x_{a_3}) · muL3H4 N) ⪰ 0`
   for EVERY 4-AP `(a_0, a_1, a_2, a_3)` in `[0, N)` and EVERY `N : Nat`!

## Headline Machine-Checked Theorems
1. **`indicator_feasibleL3LocH4`**: Soundness — every genuine 4-AP-free subset `A ⊆ [0, N)`
   induces a feasible `FeasibleL3LocH4 N 1 (muIndicator A)` of objective `|A|`.
2. **`quadLoc2H4_muL3H4_nonneg`**: For EVERY `N : Nat`, EVERY 4-AP `(a, a+d, a+2d, a+3d)` in `[0, N)`,
   and EVERY `v : Row3 → Int`, `0 ≤ quadLoc2H4 N a (a+d) (a+2d) (a+3d) (muL3H4 N) v` via:
   - exact `17`-scaled Order-2 centered-basis reduction (`sumSub_chiEval`),
   - exact linearity decomposition of `chiEval(gPos)` into `77 * diag - 32 * ∑_{u ∈ e} S_u`,
     yielding a 10-square `11×11` SoS identity (`17 * B11 ≥ 0`), a 5-square `5×5` arrowhead SoS
     (`752 * B5 ≥ 0`), and `|I \ e| = 2` positive diagonal (`19712`),
   - domination of `2 * chiEval(gErr)` against the unattenuated pure diagonal `17 * 16^|I|`
     (`17`, `272`, `4352`) via `sumPairs_is4AP22U_le_6` and `sumRange_is4AP3U_le_2`!
3. **`lasserre3_H4_loc_barrier_seventeenth_all_N`**:
   `L_3^{loc+}(H_4(N)) ≥ N / 17` for EVERY `N : Nat` with zero loss relative to `Lasserre3H4Final`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubKrawtchoukH4Loc

open Lasserre3H4 hiding ite_eq_left ite_eq_right

/-! ## Section 1. Literal Order-3 Full-Localizing Feasibility & Indicator Soundness -/

/-- Exact Order-2 localizing evaluation `(3 - x_{a0} - x_{a1} - x_{a2} - x_{a3}) · μ` on `U`. -/
def locH4Eval (a0 a1 a2 a3 : Nat) (μ : List Nat → Int) (U : List Nat) : Int :=
  3 * μ U
  - μ (unionSorted U [a0]) - μ (unionSorted U [a1])
  - μ (unionSorted U [a2]) - μ (unionSorted U [a3])

/-- Restrict an Order-3 test vector `v : Row3 → Int` to Order-2 rows (`card ≤ 2`). -/
def restrictRow2 (v : Row3 → Int) : Row3 → Int
  | .three _ _ _ => 0
  | r => v r

/-- Sum over all Order-2 canonical rows `{∅} ∪ {{i}} ∪ {{a < b}}` in `[0, N)`. -/
def sumRows2 (N : Nat) (f : Row3 → Int) : Int :=
  f .empty + sumRange N (fun i => f (.one i)) + sumPairs N (fun a b => f (.two a b))

/-- Exact Order-2 hyperedge localizing quadratic form `v^T M_2(g_e · μ) v` on `H_4(N)`. -/
def quadLoc2H4 (N a0 a1 a2 a3 : Nat) (μ : List Nat → Int) (v : Row3 → Int) : Int :=
  sumRows2 N (fun I => sumRows2 N (fun J =>
    v I * v J * locH4Eval a0 a1 a2 a3 μ (unionRow3 I J)))

/-- Full Localizing Order-3 Lasserre (Degree-6 SoS) feasibility on `H_4(N)`:
    BOTH `FeasibleL3H4 N D μ` (`M_3(μ) ⪰ 0`, `μ ≥ 0`, `μ(4-AP) = 0`) AND EVERY Order-2 4-AP
    localizing matrix `M_2((3 - ∑_{u ∈ e} x_u) · μ) ⪰ 0`! -/
structure FeasibleL3LocH4 (N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  moment : FeasibleL3H4 N D μ
  loc2_psd : ∀ a d : Nat, 0 < d → a + 3 * d < N →
    ∀ v : Row3 → Int, 0 ≤ quadLoc2H4 N a (a + d) (a + 2 * d) (a + 3 * d) μ v

private theorem sumRows2_congr {N : Nat} {f g : Row3 → Int}
    (h : ∀ I : Row3, I.valid N → I.card ≤ 2 → f I = g I) :
    sumRows2 N f = sumRows2 N g := by
  unfold sumRows2
  rw [h .empty trivial (by simp [Row3.card]),
      sumRange_congr (fun i hi => h (.one i) hi (by simp [Row3.card])),
      sumPairs_congr (fun a b hab hb => h (.two a b) ⟨hab, hb⟩ (by simp [Row3.card]))]

private theorem sumRows2_add (N : Nat) (f g : Row3 → Int) :
    sumRows2 N (fun I => f I + g I) = sumRows2 N f + sumRows2 N g := by
  unfold sumRows2; rw [sumRange_add_fn, sumPairs_add_fn]; dsimp only; omega

private theorem sumRows2_sub (N : Nat) (f g : Row3 → Int) :
    sumRows2 N (fun I => f I - g I) = sumRows2 N f - sumRows2 N g := by
  unfold sumRows2; rw [sumRange_sub_fn, sumPairs_sub_fn]; dsimp only; omega

private theorem sumRows2_mul_left (N : Nat) (c : Int) (f : Row3 → Int) :
    sumRows2 N (fun I => c * f I) = c * sumRows2 N f := by
  unfold sumRows2; rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]

private theorem sumRows2_mul_right (N : Nat) (f : Row3 → Int) (c : Int) :
    sumRows2 N (fun I => f I * c) = sumRows2 N f * c := by
  unfold sumRows2; rw [sumRange_mul_right, sumPairs_mul_right, Int.add_mul, Int.add_mul]

private theorem sumRows2_mul_sumRows2 (N : Nat) (f g : Row3 → Int) :
    sumRows2 N (fun I => sumRows2 N (fun J => f I * g J)) = sumRows2 N f * sumRows2 N g := by
  rw [sumRows2_congr (fun I _ _ => sumRows2_mul_left N (f I) g), sumRows2_mul_right]

private theorem sumRows3_eq_sumRows2_of_three_zero {N : Nat} {f : Row3 → Int}
    (h3 : ∀ a b c : Nat, a < b → b < c → c < N → f (.three a b c) = 0) :
    sumRows3 N f = sumRows2 N f := by
  unfold sumRows3 sumRows2
  rw [sumTriples_eq_zero h3, Int.add_zero]

/-- **SOUNDNESS (`indicator_feasibleL3LocH4`):** Every genuine 4-AP-free subset `A ⊆ [0, N)` induces
    a feasible `FeasibleL3LocH4 N 1 (muIndicator A)` moment vector of objective `|A|`! -/
theorem indicator_feasibleL3LocH4 (N : Nat) (A : Nat → Bool)
    (h4free : ∀ a d : Nat, 0 < d →
      ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true ∧ A (a + 3 * d) = true)) :
    FeasibleL3LocH4 N 1 (muIndicator A) := by
  refine ⟨indicator_feasibleL3H4 N A h4free, ?_⟩
  intro a d hd _ v
  let gA : Int := 3 - (if A a then 1 else 0) - (if A (a + d) then 1 else 0)
                    - (if A (a + 2 * d) then 1 else 0) - (if A (a + 3 * d) then 1 else 0)
  have hgA : 0 ≤ gA := by
    dsimp only [gA]
    have hnf := h4free a d hd
    cases ha : A a <;> cases hb : A (a + d) <;> cases hc : A (a + 2 * d) <;> cases hd' : A (a + 3 * d) <;> simp_all
  have hfac : ∀ U : List Nat, locH4Eval a (a + d) (a + 2 * d) (a + 3 * d) (muIndicator A) U =
      gA * muIndicator A U := by
    intro U; unfold locH4Eval muIndicator
    have hu : ∀ x : Nat, (if allIn A (unionSorted U [x]) then (1 : Int) else 0) =
        (if A x then 1 else 0) * (if allIn A U then 1 else 0) := by
      intro x; rw [allIn_unionSorted]
      cases h1 : allIn A U <;> cases h2 : A x <;> simp [allIn, h2]
    rw [hu a, hu (a + d), hu (a + 2 * d), hu (a + 3 * d)]
    dsimp only [gA]; repeat rw [Int.sub_mul]
  have hmul : ∀ I J : Row3,
      v I * v J * locH4Eval a (a + d) (a + 2 * d) (a + 3 * d) (muIndicator A) (unionRow3 I J) =
      gA * ((v I * muIndicator A I.toList) * (v J * muIndicator A J.toList)) := by
    intro I J; rw [hfac]
    have hU : muIndicator A (unionRow3 I J) = muIndicator A I.toList * muIndicator A J.toList := by
      unfold muIndicator unionRow3; rw [allIn_unionSorted]
      cases allIn A I.toList <;> cases allIn A J.toList <;> decide
    rw [hU]; ac_rfl
  unfold quadLoc2H4
  rw [sumRows2_congr (fun I _ _ => sumRows2_congr (fun J _ _ => hmul I J)),
      sumRows2_congr (fun I _ _ => sumRows2_mul_left N gA _),
      sumRows2_mul_left, sumRows2_mul_sumRows2]
  exact Int.mul_nonneg hgA (sq_nonneg _)

/-! ## Section 2. Exact Order-2 Centered-Basis Factorization (`sumSub_chiEval`) -/

/-- Pure Bernoulli localizer `gBern`: `47 - 16 * |S ∩ {a0, a1, a2, a3}|`. -/
def gBern (a0 a1 a2 a3 : Nat) (S : List Nat) : Int :=
  47 - 16 * (bInt (memNat a0 S = true) + bInt (memNat a1 S = true) +
             bInt (memNat a2 S = true) + bInt (memNat a3 S = true))

/-- Positive shifted Bernoulli localizer `gPos = 2 * gBern - 17`: `77 - 32 * |S ∩ e|`. -/
def gPos (a0 a1 a2 a3 : Nat) (S : List Nat) : Int :=
  77 - 32 * (bInt (memNat a0 S = true) + bInt (memNat a1 S = true) +
             bInt (memNat a2 S = true) + bInt (memNat a3 S = true))

/-- Single-vertex 4-AP error indicator `fErrU u S = (1 + 16 * [u ∈ S]) * [has4AP(S ∪ {u})]`. -/
def fErrU (u : Nat) (S : List Nat) : Int :=
  if has4APList (unionSorted S [u]) then (if memNat u S then 17 else 1) else 0

/-- Plain 4-AP indicator `f4AP S = [has4APList S]`. -/
def f4AP (S : List Nat) : Int :=
  if has4APList S then 1 else 0

/-- Full Order-2 localizing error `gErr`: `51 * [4AP(S)] - ∑_{u ∈ e} fErrU u S`. -/
def gErr (a0 a1 a2 a3 : Nat) (S : List Nat) : Int :=
  51 * f4AP S - fErrU a0 S - fErrU a1 S - fErrU a2 S - fErrU a3 S

private theorem length_unionSorted_singleton (U : List Nat) (hU : StrictlySorted U) (u : Nat) :
    (unionSorted U [u]).length = if memNat u U then U.length else U.length + 1 := by
  have h1 := length_unionSorted_add_inter U [u] hU (by trivial)
  have hcb : countBoth (fun x => memNat x U) (fun x => memNat x [u]) (unionSorted U [u]) =
      if memNat u U then 1 else 0 := by
    have haux : ∀ V : List Nat, StrictlySorted V →
        countBoth (fun x => memNat x U) (fun x => memNat x [u]) V =
        if memNat u U && memNat u V then 1 else 0 := by
      intro V hV
      induction V with
      | nil => simp [countBoth, memNat]
      | cons hd xs ih =>
        have hnot := strictlySorted_not_mem_tail hV
        dsimp only [countBoth]
        rw [ih (strictlySorted_tail hV)]
        by_cases hhu : hd = u
        · subst hhu
          have hmu : memNat hd [hd] = true := by simp [memNat]
          have hmem : memNat hd (hd :: xs) = true := by simp [memNat]
          simp only [hmu, hmem, hnot]; cases memNat hd U <;> simp
        · have hmu : memNat hd [u] = false := by simp [memNat, beq_false_of_ne hhu]
          have hmem : memNat u (hd :: xs) = memNat u xs := by
            simp [memNat, beq_false_of_ne (Ne.symm hhu)]
          simp only [hmu, hmem]; simp
    rw [haux _ (strictlySorted_unionSorted (by trivial : StrictlySorted [u]))]
    have huin : memNat u (unionSorted U [u]) = true := by
      rw [memNat_unionSorted]; simp [memNat]
    rw [huin, Bool.and_true]
  rw [hcb] at h1
  simp only [List.length_singleton] at h1
  cases hm : memNat u U <;> simp [hm] at h1 ⊢ <;> omega

private theorem locH4Eval_muL3H4_eq {N a0 a1 a2 a3 : Nat} {U : List Nat}
    (hU : StrictlySorted U) (hlen : U.length ≤ 4) :
    17 * locH4Eval a0 a1 a2 a3 (muL3H4 N) U =
    8 * pow17 (6 - U.length) * (gBern a0 a1 a2 a3 U - gErr a0 a1 a2 a3 U) := by
  have hmu_le5 : ∀ V : List Nat, V.length ≤ 5 →
      muL3H4 N V = if has4APList V then 0 else 8 * pow17 (6 - V.length) := by
    intro V hV; unfold muL3H4
    cases has4APList V with
    | true => rfl
    | false =>
      have hne6 : (V.length == 6) = false := beq_false_of_ne (by omega)
      simp [hne6]
  have hterm : ∀ u : Nat,
      17 * muL3H4 N (unionSorted U [u]) =
      8 * pow17 (6 - U.length) * ((1 + 16 * bInt (memNat u U = true)) - fErrU u U) := by
    intro u
    have hlu := length_unionSorted_singleton U hU u
    have hle5 : (unionSorted U [u]).length ≤ 5 := by
      cases hm : memNat u U <;> simp [hm] at hlu <;> omega
    rw [hmu_le5 _ hle5]; unfold fErrU
    cases hmem : memNat u U with
    | true =>
      simp only [hmem, ↓reduceIte] at hlu
      rw [hlu, bInt_pos rfl]
      cases h4 : has4APList (unionSorted U [u]) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, Int.sub_zero]
        have : (1 : Int) + 16 * 1 = 17 := by decide
        rw [this]; ac_rfl
    | false =>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hlu
      rw [hlu, bInt_neg (by decide : ¬ (false = true))]
      have hp : 17 * pow17 (6 - (U.length + 1)) = pow17 (6 - U.length) := by
        have hsub : 6 - U.length = (6 - (U.length + 1)) + 1 := by omega
        rw [hsub]; rfl
      cases h4 : has4APList (unionSorted U [u]) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, Int.sub_zero, Int.mul_zero, Int.add_zero, Int.mul_one]
        calc 17 * (8 * pow17 (6 - (U.length + 1))) = 8 * (17 * pow17 (6 - (U.length + 1))) := by ac_rfl
          _ = 8 * pow17 (6 - U.length) := by rw [hp]
  have hmain : 17 * (3 * muL3H4 N U) =
      8 * pow17 (6 - U.length) * (51 - 51 * f4AP U) := by
    rw [hmu_le5 U (by omega)]; unfold f4AP
    cases has4APList U with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Int.mul_zero, Int.sub_zero]
      have : (17 : Int) * (3 * (8 * pow17 (6 - U.length))) = 8 * pow17 (6 - U.length) * 51 := by
        have h51 : (17 : Int) * 3 = 51 := rfl; rw [← h51]; ac_rfl
      exact this
  unfold locH4Eval gBern gErr
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
      hmain, hterm a0, hterm a1, hterm a2, hterm a3]
  generalize pow17 (6 - U.length) = P
  generalize bInt (memNat a0 U = true) = b0
  generalize bInt (memNat a1 U = true) = b1
  generalize bInt (memNat a2 U = true) = b2
  generalize bInt (memNat a3 U = true) = b3
  generalize f4AP U = hU4
  generalize fErrU a0 U = e0; generalize fErrU a1 U = e1
  generalize fErrU a2 U = e2; generalize fErrU a3 U = e3
  grind

/-- Exact pairwise centered-basis synthesis for ANY function `f : List Nat → Int` on `Row3`! -/
theorem sumRows3_sub_chi_eq {N : Nat} {K L : Row3} (hK : K.valid N) (hL : L.valid N)
    (f : List Nat → Int) :
    pow17 (6 - K.card - L.card) *
      sumRows3 N (fun I => if I.sub K then
        sumRows3 N (fun J => if J.sub L then chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J) else 0)
      else 0) =
    pow17 (6 - (unionRow3 K L).length) * f (unionRow3 K L) := by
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
        chiEval (fun x => (row3OfList (filterPred inI U)).mem x) (fun x => J.mem x) f (unionRow3 (row3OfList (filterPred inI U)) J)
      else 0) =
      sumSub (fun x => L.mem x) U (fun inJ =>
        chiEval (fun x => (row3OfList (filterPred inI U)).mem x)
                (fun x => (row3OfList (filterPred inJ U)).mem x) f
                (unionRow3 (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U)))) :=
    fun inI => sumRows3_sub_eq_sumSub hL U hU hLU _
  rw [sumSub_congr _ _ _ _ hinner]
  have hmemU_lt : ∀ x, memNat x U = true → x < N := by
    intro x hx; unfold U unionRow3 at hx
    rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hx
    have hlt : ∀ {R : Row3}, R.valid N → R.mem x = true → x < N := by
      intro R hR hm
      cases R with
      | empty => simp [Row3.mem] at hm
      | one i => simp [Row3.mem] at hm; subst hm; exact hR
      | two a b =>
        simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at hm
        obtain ⟨hab, hb⟩ := hR; rcases hm with rfl | rfl <;> omega
      | three a b c =>
        simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at hm
        obtain ⟨hab, hbc, hc⟩ := hR; rcases hm with (rfl | rfl) | rfl <;> omega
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
  have hsum_eq :
      sumSub (fun x => K.mem x) U (fun inI =>
        sumSub (fun x => L.mem x) U (fun inJ =>
          chiEval (fun x => (row3OfList (filterPred inI U)).mem x)
                  (fun x => (row3OfList (filterPred inJ U)).mem x) f
                  (unionRow3 (row3OfList (filterPred inI U)) (row3OfList (filterPred inJ U))))) =
      sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEval inI inJ f U)) := by
    apply sumSub_congr_supported; intro inI hIK
    apply sumSub_congr_supported; intro inJ hJL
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
      intro z; rw [← memNat_row3_toList, row3OfList_toList hIlen, memNat_filterPred]
      cases hz : inI z with | false => simp | true => simp [(hIK z hz).2]
    have hJmem : ∀ z, J.mem z = inJ z := by
      intro z; rw [← memNat_row3_toList, row3OfList_toList hJlen, memNat_filterPred]
      cases hz : inJ z with | false => simp | true => simp [(hJL z hz).2]
    have hUij : unionRow3 I J = filterPred (fun x => inI x || inJ x) U := by
      apply strictlySorted_ext
        (strictlySorted_unionSorted (strictlySorted_row3_toList hJval))
        (strictlySorted_filterPred _ hU)
      intro z
      simp only [memNat_unionSorted, memNat_row3_toList, memNat_filterPred, hImem z, hJmem z]
      cases h1 : inI z with
      | true => simp [(hIK z h1).2]
      | false => cases h2 : inJ z with | true => simp [(hJL z h2).2] | false => simp
    rw [hUij, chiEval_congr_pred (fun z _ => hImem z) (fun z _ => hJmem z) (fun _ => rfl),
        ← chiEval_skip_extra inI inJ f U]
  rw [hsum_eq, sumSub_chiEval _ _ U hU f]
  have hfiltKL : filterPred (fun x => K.mem x || L.mem x) U = U := by
    apply strictlySorted_ext (strictlySorted_filterPred _ hU) hU
    intro z; rw [memNat_filterPred]
    cases h : memNat z U with
    | false => simp
    | true =>
      have hor : (K.mem z || L.mem z) = true := by
        unfold U unionRow3 at h; rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList] at h; exact h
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
  have hexp : (6 - K.card - L.card) + countBoth (fun x => K.mem x) (fun x => L.mem x) U = 6 - U.length := by
    rw [hcb_eq]; unfold U unionRow3 at ⊢; omega
  rw [← Int.mul_assoc, ← pow17_add, hexp]

/-- Exact global Order-2 centered-basis identity via `sumRows3_sub_chi_eq`! -/
theorem quad2_centered_eq (N : Nat) (f : List Nat → Int) (v : Row3 → Int) :
    let W := W3 N (restrictRow2 v)
    sumRows2 N (fun K => sumRows2 N (fun L =>
      v K * v L * (pow17 (6 - (unionRow3 K L).length) * f (unionRow3 K L)))) =
    sumRows2 N (fun I => sumRows2 N (fun J =>
      W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J))) := by
  dsimp only
  let v2 := restrictRow2 v
  have hW3_zero : ∀ a b c : Nat, a < b → b < c → c < N → W3 N v2 (.three a b c) = 0 := by
    intro a b c hab hbc _
    unfold W3 sumRows3
    have h0 : Row3.sub (.three a b c) .empty = false := rfl
    have h1 : ∀ i : Nat, Row3.sub (.three a b c) (.one i) = false := by
      intro i; dsimp only [Row3.sub, Row3.mem]
      by_cases ha : a = i
      · subst ha; have hnb : (b == a) = false := beq_false_of_ne (by omega); simp [hnb]
      · have hna : (a == i) = false := beq_false_of_ne ha; simp [hna]
    have h2 : ∀ x y : Nat, Row3.sub (.three a b c) (.two x y) = false := by
      intro x y; dsimp only [Row3.sub, Row3.mem]
      by_cases ha1 : a = x
      · by_cases hb2 : b = y
        · have hc1 : (c == x) = false := beq_false_of_ne (by omega)
          have hc2 : (c == y) = false := beq_false_of_ne (by omega)
          simp [hc1, hc2]
        · have hb1 : (b == x) = false := beq_false_of_ne (by omega)
          have hb2' : (b == y) = false := beq_false_of_ne hb2
          simp [hb1, hb2']
      · by_cases ha2 : a = y
        · by_cases hb1 : b = x
          · have hc1 : (c == x) = false := beq_false_of_ne (by omega)
            have hc2 : (c == y) = false := beq_false_of_ne (by omega)
            simp [hc1, hc2]
          · have hb1' : (b == x) = false := beq_false_of_ne hb1
            have hb2 : (b == y) = false := beq_false_of_ne (by omega)
            simp [hb1', hb2]
        · simp [beq_false_of_ne ha1, beq_false_of_ne ha2]
    have h3 : ∀ x y z : Nat, (if Row3.sub (.three a b c) (.three x y z) then pow17 (3 - 3) * v2 (.three x y z) else 0) = 0 := by
      intro x y z; dsimp only [v2, restrictRow2]; split <;> simp
    dsimp only [Row3.card]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rw [sumRange_eq_zero (fun i _ => by simp [h1 i]),
        sumPairs_eq_zero (fun x y _ _ => by simp [h2 x y]),
        sumTriples_eq_zero (fun x y z _ _ _ => h3 x y z)]; rfl
  have hRHS_eq :
      sumRows2 N (fun I => sumRows2 N (fun J =>
        W3 N v2 I * W3 N v2 J * chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J))) =
      sumRows3 N (fun I => sumRows3 N (fun J =>
        W3 N v2 I * W3 N v2 J * chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J))) := by
    rw [sumRows3_eq_sumRows2_of_three_zero (fun a b c hab hbc hc => by
          rw [hW3_zero a b c hab hbc hc]
          have hz : ∀ J : Row3, 0 * W3 N v2 J * chiEval (fun x => (Row3.three a b c).mem x) (fun x => J.mem x) f (unionRow3 (.three a b c) J) = 0 :=
            fun _ => by simp
          rw [sumRows3_congr (fun J _ => hz J)]
          unfold sumRows3; rw [sumRange_eq_zero (fun _ _ => rfl), sumPairs_eq_zero (fun _ _ _ _ => rfl), sumTriples_eq_zero (fun _ _ _ _ _ _ => rfl)]; rfl)]
    apply sumRows2_congr; intro I _ _
    exact (sumRows3_eq_sumRows2_of_three_zero (fun a b c hab hbc hc => by rw [hW3_zero a b c hab hbc hc]; simp)).symm
  have hLHS_eq :
      sumRows2 N (fun K => sumRows2 N (fun L =>
        v K * v L * (pow17 (6 - (unionRow3 K L).length) * f (unionRow3 K L)))) =
      sumRows3 N (fun K => sumRows3 N (fun L =>
        v2 K * v2 L * (pow17 (6 - (unionRow3 K L).length) * f (unionRow3 K L)))) := by
    rw [sumRows3_eq_sumRows2_of_three_zero (fun a b c _ _ _ => by
          have hz : ∀ L : Row3, v2 (.three a b c) * v2 L * (pow17 (6 - (unionRow3 (.three a b c) L).length) * f (unionRow3 (.three a b c) L)) = 0 :=
            fun _ => by dsimp only [v2, restrictRow2]; simp
          rw [sumRows3_congr (fun L _ => hz L)]
          unfold sumRows3; rw [sumRange_eq_zero (fun _ _ => rfl), sumPairs_eq_zero (fun _ _ _ _ => rfl), sumTriples_eq_zero (fun _ _ _ _ _ _ => rfl)]; rfl)]
    apply sumRows2_congr; intro K _ hKc
    rw [sumRows3_eq_sumRows2_of_three_zero (fun a b c _ _ _ => by dsimp only [v2, restrictRow2]; simp)]
    apply sumRows2_congr; intro L _ hLc
    have hvK : v2 K = v K := by cases K <;> first | rfl | (simp [Row3.card] at hKc)
    have hvL : v2 L = v L := by cases L <;> first | rfl | (simp [Row3.card] at hLc)
    rw [hvK, hvL]
  rw [hLHS_eq, hRHS_eq]; symm
  have hW : ∀ I J : Row3,
      W3 N v2 I * W3 N v2 J * chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J) =
      sumRows3 N (fun K => sumRows3 N (fun L =>
        (if I.sub K then pow17 (3 - K.card) * v2 K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v2 L else 0) *
        chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J))) := by
    intro I J; unfold W3
    rw [← sumRows3_mul_sumRows3, ← sumRows3_mul_right]
    apply sumRows3_congr; intro K _; rw [← sumRows3_mul_right]
  rw [sumRows3_congr (fun I _ => sumRows3_congr (fun J _ => hW I J))]
  have hswap1 : ∀ I : Row3,
      sumRows3 N (fun J => sumRows3 N (fun K => sumRows3 N (fun L =>
        (if I.sub K then pow17 (3 - K.card) * v2 K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v2 L else 0) *
        chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J)))) =
      sumRows3 N (fun K => sumRows3 N (fun L => sumRows3 N (fun J =>
        (if I.sub K then pow17 (3 - K.card) * v2 K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v2 L else 0) *
        chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J)))) := by
    intro I; rw [sumRows3_swap_sumRows3]
    apply sumRows3_congr; intro K _; exact sumRows3_swap_sumRows3 N _
  rw [sumRows3_congr (fun I _ => hswap1 I), sumRows3_swap_sumRows3]
  apply sumRows3_congr; intro K hK
  rw [sumRows3_swap_sumRows3]
  apply sumRows3_congr; intro L hL
  have hKcard : K.card ≤ 3 := by cases K <;> simp [Row3.card]
  have hLcard : L.card ≤ 3 := by cases L <;> simp [Row3.card]
  have hfactor : ∀ I J : Row3,
      (if I.sub K then pow17 (3 - K.card) * v2 K else 0) *
      (if J.sub L then pow17 (3 - L.card) * v2 L else 0) *
      chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J) =
      (v2 K * v2 L * pow17 (6 - K.card - L.card)) *
      (if I.sub K then (if J.sub L then chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J) else 0) else 0) := by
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
        (if I.sub K then pow17 (3 - K.card) * v2 K else 0) *
        (if J.sub L then pow17 (3 - L.card) * v2 L else 0) *
        chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J))) =
      (v2 K * v2 L * pow17 (6 - K.card - L.card)) *
      sumRows3 N (fun I => if I.sub K then
        sumRows3 N (fun J => if J.sub L then chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J) else 0)
      else 0) := by
    rw [sumRows3_congr (fun I _ => sumRows3_congr (fun J _ => hfactor I J)),
        sumRows3_congr (fun I _ => sumRows3_mul_left N _ _), sumRows3_mul_left]
    congr 1; apply sumRows3_congr; intro I _
    by_cases h1 : I.sub K = true
    · simp [h1]
    · rw [ite_eq_right h1]; unfold sumRows3; dsimp only
      rw [ite_eq_right h1, sumRange_eq_zero (fun _ _ => ite_eq_right h1),
          sumPairs_eq_zero (fun _ _ _ _ => ite_eq_right h1),
          sumTriples_eq_zero (fun _ _ _ _ _ _ => ite_eq_right h1)]; rfl
  rw [hsimp, Int.mul_assoc, sumRows3_sub_chi_eq hK hL f]

/-! ## Section 3. Linearity of `chiEval`, Pure Diagonal `17 * 16^|I|`, and Single-Vertex Indicator `S_u` -/

theorem chiEval_add (inI inJ : Nat → Bool) (f g : List Nat → Int) (U : List Nat) :
    chiEval inI inJ (fun S => f S + g S) U = chiEval inI inJ f U + chiEval inI inJ g U := by
  induction U generalizing f g with
  | nil => rfl
  | cons hd xs ih =>
    dsimp only [chiEval]; rw [ih, ih]; cases inI hd <;> cases inJ hd <;> dsimp only <;> omega

theorem chiEval_sub (inI inJ : Nat → Bool) (f g : List Nat → Int) (U : List Nat) :
    chiEval inI inJ (fun S => f S - g S) U = chiEval inI inJ f U - chiEval inI inJ g U := by
  induction U generalizing f g with
  | nil => rfl
  | cons hd xs ih =>
    dsimp only [chiEval]; rw [ih, ih]; cases inI hd <;> cases inJ hd <;> dsimp only <;> omega

theorem chiEval_mul_const (inI inJ : Nat → Bool) (c : Int) (f : List Nat → Int) (U : List Nat) :
    chiEval inI inJ (fun S => c * f S) U = c * chiEval inI inJ f U := by
  induction U generalizing f with
  | nil => rfl
  | cons hd xs ih =>
    dsimp only [chiEval]; rw [ih, ih]
    cases inI hd <;> cases inJ hd
    · rfl
    · rw [Int.mul_sub]
    · rw [Int.mul_sub]
    · rw [Int.mul_add]
      have : 15 * (c * chiEval inI inJ (fun S => f (hd :: S)) xs) =
          c * (15 * chiEval inI inJ (fun S => f (hd :: S)) xs) := by ac_rfl
      rw [this]

private theorem chiEval_zero (inI inJ : Nat → Bool) (U : List Nat) :
    chiEval inI inJ (fun _ => 0) U = 0 := by
  induction U with
  | nil => rfl
  | cons hd xs ih => dsimp only [chiEval]; rw [ih]; cases inI hd <;> cases inJ hd <;> simp

private theorem chiEval_const (inI inJ : Nat → Bool) (c : Int) (U : List Nat) :
    8 * chiEval inI inJ (fun _ => c) U = c * bernEval inI inJ U := by
  induction U with
  | nil => dsimp only [chiEval, bernEval]; exact Int.mul_comm 8 c
  | cons hd xs ih =>
    dsimp only [chiEval, bernEval]
    cases inI hd <;> cases inJ hd
    · exact ih
    · rw [Int.sub_self, Int.mul_zero, Int.mul_zero]
    · rw [Int.sub_self, Int.mul_zero, Int.mul_zero]
    · have h16 : 15 * chiEval inI inJ (fun _ => c) xs + chiEval inI inJ (fun _ => c) xs =
          16 * chiEval inI inJ (fun _ => c) xs := by omega
      rw [h16]
      calc 8 * (16 * chiEval inI inJ (fun _ => c) xs) = 16 * (8 * chiEval inI inJ (fun _ => c) xs) := by ac_rfl
        _ = 16 * (c * bernEval inI inJ xs) := by rw [ih]
        _ = c * (16 * bernEval inI inJ xs) := by ac_rfl

private def diagRow2Scale (c : Int) : Row3 → Int
  | .empty => c
  | .one _ => 16 * c
  | .two _ _ => 256 * c
  | .three _ _ _ => 0

private theorem chiEval_const_row {N : Nat} (c : Int) {I J : Row3} (hI : I.valid N) (hJ : J.valid N)
    (hIc : I.card ≤ 2) :
    chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => c) (unionRow3 I J) =
    if I = J then diagRow2Scale c I else 0 := by
  have h8 := chiEval_const (fun x => I.mem x) (fun x => J.mem x) c (unionRow3 I J)
  rw [bernEval_eq_bernDiag hI hJ] at h8
  unfold bernDiag at h8
  by_cases hIJ : I = J
  · subst hIJ; rw [ite_eq_left rfl] at h8 ⊢
    cases I with
    | empty => dsimp only [diagRow2Scale] at h8 ⊢; grind
    | one _ => dsimp only [diagRow2Scale] at h8 ⊢; grind
    | two _ _ => dsimp only [diagRow2Scale] at h8 ⊢; grind
    | three _ _ _ => simp [Row3.card] at hIc
  · rw [ite_eq_right hIJ] at h8 ⊢; omega

/-- Exact closed-form evaluation of `chiEval` on the single-vertex indicator `bInt (memNat u S = true)`! -/
private theorem chiEval_mem_vertex (inI inJ : Nat → Bool) (u : Nat) (U : List Nat) (hU : StrictlySorted U) :
    8 * chiEval inI inJ (fun S => bInt (memNat u S = true)) U =
    if memNat u U = false then 0
    else
      (match inI u, inJ u with
       | false, false => 0
       | true, false => 1
       | false, true => 1
       | true, true => 15) *
      bernEval (fun x => if x == u then false else inI x) (fun x => if x == u then false else inJ x) U := by
  induction U with
  | nil => simp [chiEval, memNat, bInt]
  | cons hd xs ih =>
    have hnot := strictlySorted_not_mem_tail hU
    have hst := strictlySorted_tail hU
    by_cases hhu : hd = u
    · subst hhu
      have hmem : memNat hd (hd :: xs) = true := by simp [memNat]
      simp only [hmem, Bool.true_eq_false, ↓reduceIte]
      have htake : chiEval inI inJ (fun S => bInt (memNat hd (hd :: S) = true)) xs =
          chiEval inI inJ (fun _ => 1) xs :=
        chiEval_congr_pred (fun _ _ => rfl) (fun _ _ => rfl) (fun S => by simp [memNat, bInt])
      have hskip : chiEval inI inJ (fun S => bInt (memNat hd S = true)) xs = 0 := by
        have h8 := ih hst; rw [ite_eq_left hnot] at h8; omega
      have hbern_xs : bernEval (fun x => if x == hd then false else inI x)
            (fun x => if x == hd then false else inJ x) (hd :: xs) = bernEval inI inJ xs := by
        dsimp only [bernEval]; simp only [beq_self_eq_true, ite_true]
        apply bernEval_congr_pred
        · intro z hz
          have hne : (z == hd) = false := beq_false_of_ne (fun e => by subst e; rw [hnot] at hz; cases hz)
          simp [hne]
        · intro z hz
          have hne : (z == hd) = false := beq_false_of_ne (fun e => by subst e; rw [hnot] at hz; cases hz)
          simp [hne]
      dsimp only [chiEval]
      rw [htake, hskip, hbern_xs]
      have h1 := chiEval_const inI inJ 1 xs
      rw [Int.one_mul] at h1
      cases inI hd <;> cases inJ hd
      · simp
      · simp only [Int.sub_zero, Int.one_mul]; exact h1
      · simp only [Int.sub_zero, Int.one_mul]; exact h1
      · simp only [Int.add_zero]
        calc 8 * (15 * chiEval inI inJ (fun _ => 1) xs) = 15 * (8 * chiEval inI inJ (fun _ => 1) xs) := by ac_rfl
          _ = 15 * bernEval inI inJ xs := by rw [h1]
    · have hne_hd : (hd == u) = false := beq_false_of_ne hhu
      have hne_u : (u == hd) = false := beq_false_of_ne (Ne.symm hhu)
      have hmem : memNat u (hd :: xs) = memNat u xs := by simp [memNat, hne_u]
      have htake : chiEval inI inJ (fun S => bInt (memNat u (hd :: S) = true)) xs =
          chiEval inI inJ (fun S => bInt (memNat u S = true)) xs :=
        chiEval_congr_pred (fun _ _ => rfl) (fun _ _ => rfl) (fun S => by simp [memNat, hne_u])
      dsimp only [chiEval, bernEval]
      simp only [htake, hmem, hne_hd, Bool.false_eq_true, ↓reduceIte]
      have hih := ih hst
      cases hmx : memNat u xs with
      | false =>
        simp only [hmx, ↓reduceIte] at hih ⊢
        have hz : chiEval inI inJ (fun S => bInt (memNat u S = true)) xs = 0 := by omega
        rw [hz]; cases inI hd <;> cases inJ hd <;> simp
      | true =>
        simp only [hmx, Bool.true_eq_false, ↓reduceIte] at hih ⊢
        cases inI hd <;> cases inJ hd
        · exact hih
        · simp
        · simp
        · have h16 : 15 * chiEval inI inJ (fun S => bInt (memNat u S = true)) xs +
              chiEval inI inJ (fun S => bInt (memNat u S = true)) xs =
              16 * chiEval inI inJ (fun S => bInt (memNat u S = true)) xs := by omega
          rw [h16]
          calc 8 * (16 * chiEval inI inJ (fun S => bInt (memNat u S = true)) xs)
              = 16 * (8 * chiEval inI inJ (fun S => bInt (memNat u S = true)) xs) := by ac_rfl
            _ = 16 * ((match inI u, inJ u with | false, false => 0 | true, false => 1 | false, true => 1 | true, true => 15) *
                  bernEval (fun x => if x == u then false else inI x) (fun x => if x == u then false else inJ x) xs) := by rw [hih]
            _ = (match inI u, inJ u with | false, false => 0 | true, false => 1 | false, true => 1 | true, true => 15) *
                  (16 * bernEval (fun x => if x == u then false else inI x) (fun x => if x == u then false else inJ x) xs) := by ac_rfl

/-- Canonical ordered pair row `{x, y}` (`x ≠ y`). -/
private def mkPairRow (x y : Nat) : Row3 :=
  if x < y then .two x y else .two y x

private theorem mkPairRow_comm (x y : Nat) (h : x ≠ y) : mkPairRow x y = mkPairRow y x := by
  unfold mkPairRow; by_cases hlt : x < y
  · rw [ite_eq_left hlt, ite_eq_right (by omega)]
  · rw [ite_eq_right hlt, ite_eq_left (by omega)]

/-- Exact Order-2 quadratic form of the single-vertex indicator `bInt (memNat u S = true)`! -/
private theorem quad2_mem_vertex_eq {N u : Nat} (hu : u < N) (W : Row3 → Int) :
    sumRows2 N (fun I => sumRows2 N (fun J =>
      W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat u S = true)) (unionRow3 I J))) =
    2 * W .empty * W (.one u) + 15 * (W (.one u) * W (.one u)) +
    sumRange N (fun y => if y = u then 0 else
      32 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))) := by
  -- Helper: evaluate `chiEval` on all 9 combinations of Order-2 rows `(I, J)` via `chiEval_mem_vertex`!
  have heval : ∀ I J : Row3, I.valid N → J.valid N → I.card ≤ 2 → J.card ≤ 2 →
      chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat u S = true)) (unionRow3 I J) =
      match I, J with
      | .empty, .one j => if j = u then 1 else 0
      | .one i, .empty => if i = u then 1 else 0
      | .one i, .one j => if i = u ∧ j = u then 15 else 0
      | .one i, .two c d => if i ≠ u ∧ ((c = i ∧ d = u) ∨ (c = u ∧ d = i)) then 16 else 0
      | .two a b, .one j => if j ≠ u ∧ ((a = j ∧ b = u) ∨ (a = u ∧ b = j)) then 16 else 0
      | .two a b, .two c d => if a = c ∧ b = d ∧ (a = u ∨ b = u) then 240 else 0
      | _, _ => 0 := by
    intro I J hI hJ _ _
    classical
    -- Note: `bernEval (remove u from I) (remove u from J) (I ∪ J)` = `8 * 16^k` iff `I \ {u} = J \ {u}`!
    have hbern_iff : ∀ (p q : Nat → Bool) (V : List Nat), StrictlySorted V →
        bernEval p q V = if (∀ x, memNat x V = true → p x = q x) then 8 * ((16 : Int) ^ countBoth p q V) else 0 := by
      intro p q V hV
      induction V with
      | nil =>
        dsimp only [bernEval, countBoth]
        rw [ite_eq_left (show ∀ x, memNat x [] = true → p x = q x from fun _ h => False.elim (Bool.false_ne_true h))]; rfl
      | cons hd xs ih =>
        dsimp only [bernEval, countBoth]
        rw [ih (strictlySorted_tail hV)]
        have hall : (∀ x, memNat x (hd :: xs) = true → p x = q x) ↔
            (p hd = q hd ∧ ∀ x, memNat x xs = true → p x = q x) := by
          constructor
          · intro h; exact ⟨h hd (by simp [memNat]), fun x hx => h x (by simp [memNat, hx])⟩
          · rintro ⟨h1, h2⟩ x hx
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hx
            rcases hx with rfl | hx'; exact h1; exact h2 x hx'
        cases hp : p hd <;> cases hq : q hd
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hxs : ∀ x, memNat x xs = true → p x = q x
          · rw [ite_eq_left hxs, ite_eq_left (hall.mpr ⟨by rw [hp, hq], hxs⟩)]
          · rw [ite_eq_right hxs, ite_eq_right (fun h => hxs (hall.mp h).2)]
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [ite_eq_right (fun h => by have := (hall.mp h).1; rw [hp, hq] at this; cases this)]
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [ite_eq_right (fun h => by have := (hall.mp h).1; rw [hp, hq] at this; cases this)]
        · simp only [Bool.and_true, ↓reduceIte]
          by_cases hxs : ∀ x, memNat x xs = true → p x = q x
          · rw [ite_eq_left hxs, ite_eq_left (hall.mpr ⟨by rw [hp, hq], hxs⟩),
                Nat.add_comm 1, Int.pow_succ]
            ac_rfl
          · rw [ite_eq_right hxs, ite_eq_right (fun h => hxs (hall.mp h).2), Int.mul_zero]
    have h8_of : ∀ (p q : Nat → Bool) (U : List Nat), StrictlySorted U →
        8 * chiEval p q (fun S => bInt (memNat u S = true)) U =
        if memNat u U = false then 0
        else
          (match p u, q u with
           | false, false => 0 | true, false => 1 | false, true => 1 | true, true => 15) *
          if (∀ x, memNat x U = true →
              (if x == u then false else p x) = (if x == u then false else q x))
          then 8 * ((16 : Int) ^ countBoth (fun x => if x == u then false else p x)
                                           (fun x => if x == u then false else q x) U)
          else 0 := by
      intro p q U hU
      have h := chiEval_mem_vertex p q u U hU
      rw [hbern_iff _ _ U hU] at h; exact h
    cases I with
    | empty =>
      cases J with
      | empty =>
        change chiEval (fun _ => false) (fun _ => false) _ [] = 0
        have h8 := h8_of (fun _ => false) (fun _ => false) [] trivial
        simp only [memNat, ↓reduceIte] at h8; omega
      | one j =>
        change chiEval (fun _ => false) (fun x => x == j) _ [j] = if j = u then 1 else 0
        have h8 := h8_of (fun _ => false) (fun x => x == j) [j] trivial
        by_cases hj : j = u
        · subst hj
          have hall : ∀ x, memNat x [j] = true → (if x == j then false else false) = (if x == j then false else x == j) := by
            intro x hx; simp [memNat] at hx; subst hx; simp
          have hm : memNat j [j] = true := by simp [memNat]
          rw [ite_eq_right (by rw [hm]; decide), ite_eq_left hall] at h8
          simp only [beq_self_eq_true, countBoth, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
                     Nat.zero_add, Int.pow_zero, Int.mul_one] at h8
          simp only [↓reduceIte]; omega
        · simp only [memNat, beq_false_of_ne (Ne.symm hj), Bool.or_false, ↓reduceIte] at h8
          rw [ite_eq_right hj]; omega
      | two c d =>
        obtain ⟨hcd, _⟩ := hJ
        change chiEval (fun _ => false) (fun x => x == c || x == d) _ [c, d] = 0
        have h8 := h8_of (fun _ => false) (fun x => x == c || x == d) [c, d] ⟨hcd, trivial⟩
        by_cases huU : memNat u [c, d] = false
        · rw [ite_eq_left huU] at h8; omega
        · rw [ite_eq_right huU] at h8
          have hno : ¬ (∀ x, memNat x [c, d] = true →
              (if x == u then false else false) = (if x == u then false else (x == c || x == d))) := by
            intro hall
            by_cases hcu : c = u
            · have hd := hall d (by simp [memNat])
              simp [beq_false_of_ne (by omega : d ≠ u)] at hd
            · have hc := hall c (by simp [memNat])
              simp [beq_false_of_ne hcu] at hc
          rw [ite_eq_right hno, Int.mul_zero] at h8; omega
      | three _ _ _ => simp [Row3.card] at *
    | one i =>
      cases J with
      | empty =>
        change chiEval (fun x => x == i) (fun _ => false) _ [i] = if i = u then 1 else 0
        have h8 := h8_of (fun x => x == i) (fun _ => false) [i] trivial
        by_cases hi : i = u
        · subst hi
          have hall : ∀ x, memNat x [i] = true → (if x == i then false else x == i) = (if x == i then false else false) := by
            intro x hx; simp [memNat] at hx; subst hx; simp
          have hm : memNat i [i] = true := by simp [memNat]
          rw [ite_eq_right (by rw [hm]; decide), ite_eq_left hall] at h8
          simp only [beq_self_eq_true, countBoth, ↓reduceIte, Bool.and_false, Bool.false_eq_true,
                     Nat.zero_add, Int.pow_zero, Int.mul_one] at h8
          simp only [↓reduceIte]; omega
        · simp only [memNat, beq_false_of_ne (Ne.symm hi), Bool.or_false, ↓reduceIte] at h8
          rw [ite_eq_right hi]; omega
      | one j =>
        change chiEval (fun x => x == i) (fun x => x == j) _ (unionSorted [i] [j]) = if i = u ∧ j = u then 15 else 0
        by_cases hi : i = u
        · subst hi
          by_cases hj : j = i
          · subst hj
            have hUeq : unionSorted [j] [j] = [j] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (by trivial : StrictlySorted [j])) (by trivial)
              intro z; rw [memNat_unionSorted]; simp only [memNat, Bool.or_false, Bool.or_self]
            rw [hUeq]
            have h8 := h8_of (fun x => x == j) (fun x => x == j) [j] trivial
            have hall : ∀ x, memNat x [j] = true → (if x == j then false else x == j) = (if x == j then false else x == j) := fun _ _ => rfl
            have hm : memNat j [j] = true := by simp [memNat]
            rw [ite_eq_right (by rw [hm]; decide), ite_eq_left hall] at h8
            simp only [beq_self_eq_true, countBoth, ↓reduceIte, Bool.and_self, Bool.false_eq_true,
                       Nat.zero_add, Int.pow_zero, Int.mul_one] at h8
            simp only [and_self, ↓reduceIte]; omega
          · rw [ite_eq_right (by omega : ¬ (i = i ∧ j = i))]
            have h8 := h8_of (fun x => x == i) (fun x => x == j) (unionSorted [i] [j]) (strictlySorted_unionSorted (by trivial : StrictlySorted [j]))
            have hmem : memNat i (unionSorted [i] [j]) = true := by rw [memNat_unionSorted]; simp [memNat]
            have hno : ¬ (∀ x, memNat x (unionSorted [i] [j]) = true →
                (if x == i then false else x == i) = (if x == i then false else x == j)) := by
              intro hall
              have hmj : memNat j (unionSorted [i] [j]) = true := by rw [memNat_unionSorted]; simp [memNat]
              have h1 := hall j hmj
              simp [beq_false_of_ne hj] at h1
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_right hno, Int.mul_zero] at h8; omega
        · rw [ite_eq_right (by omega : ¬ (i = u ∧ j = u))]
          have h8 := h8_of (fun x => x == i) (fun x => x == j) (unionSorted [i] [j]) (strictlySorted_unionSorted (by trivial : StrictlySorted [j]))
          by_cases huU : memNat u (unionSorted [i] [j]) = false
          · rw [ite_eq_left huU] at h8; omega
          · rw [ite_eq_right huU] at h8
            have hno : ¬ (∀ x, memNat x (unionSorted [i] [j]) = true →
                (if x == u then false else x == i) = (if x == u then false else x == j)) := by
              intro hall
              have hmi : memNat i (unionSorted [i] [j]) = true := by rw [memNat_unionSorted]; simp [memNat]
              have h1 := hall i hmi
              have hju : j = u := by
                rw [memNat_unionSorted] at huU
                simp [memNat, beq_false_of_ne (Ne.symm hi)] at huU; exact huU.symm
              subst hju; simp [beq_false_of_ne hi] at h1
            rw [ite_eq_right hno, Int.mul_zero] at h8; omega
      | two c d =>
        obtain ⟨hcd, _⟩ := hJ
        change chiEval (fun x => x == i) (fun x => x == c || x == d) _ (unionSorted [i] [c, d]) = if i ≠ u ∧ (c = i ∧ d = u ∨ c = u ∧ d = i) then 16 else 0
        by_cases hcond : i ≠ u ∧ ((c = i ∧ d = u) ∨ (c = u ∧ d = i))
        · rw [ite_eq_left hcond]
          rcases hcond with ⟨hiu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hUeq : unionSorted [c] [c, d] = [c, d] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [c, d] from ⟨hcd, trivial⟩))
                (show StrictlySorted [c, d] from ⟨hcd, trivial⟩)
              intro z; rw [memNat_unionSorted]; simp only [memNat, Bool.or_false]; cases z == c <;> cases z == d <;> rfl
            rw [hUeq]
            have h8 := h8_of (fun x => x == c) (fun x => x == c || x == d) [c, d] ⟨hcd, trivial⟩
            have hmem : memNat d [c, d] = true := by simp [memNat]
            have hall : ∀ x, memNat x [c, d] = true →
                (if x == d then false else x == c) = (if x == d then false else (x == c || x == d)) := by
              intro x _; by_cases hxd : x = d <;> simp [hxd]
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_left hall] at h8
            simp [beq_false_of_ne hiu, beq_false_of_ne (Ne.symm hiu), countBoth] at h8; omega
          · have hUeq : unionSorted [d] [c, d] = [c, d] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [c, d] from ⟨hcd, trivial⟩))
                (show StrictlySorted [c, d] from ⟨hcd, trivial⟩)
              intro z; rw [memNat_unionSorted]; simp only [memNat, Bool.or_false]; cases z == c <;> cases z == d <;> rfl
            rw [hUeq]
            have h8 := h8_of (fun x => x == d) (fun x => x == c || x == d) [c, d] ⟨hcd, trivial⟩
            have hmem : memNat c [c, d] = true := by simp [memNat]
            have hall : ∀ x, memNat x [c, d] = true →
                (if x == c then false else x == d) = (if x == c then false else (x == c || x == d)) := by
              intro x _; by_cases hxc : x = c <;> simp [hxc]
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_left hall] at h8
            simp [beq_false_of_ne hiu, beq_false_of_ne (Ne.symm hiu), countBoth] at h8; omega
        · rw [ite_eq_right hcond]
          have h8 := h8_of (fun x => x == i) (fun x => x == c || x == d) (unionSorted [i] [c, d]) (strictlySorted_unionSorted ⟨hcd, trivial⟩)
          by_cases huU : memNat u (unionSorted [i] [c, d]) = false
          · rw [ite_eq_left huU] at h8; omega
          · rw [ite_eq_right huU] at h8
            have hno : ¬ (∀ x, memNat x (unionSorted [i] [c, d]) = true →
                (if x == u then false else x == i) = (if x == u then false else (x == c || x == d))) := by
              intro hall
              have hmc : memNat c (unionSorted [i] [c, d]) = true := by rw [memNat_unionSorted]; simp [memNat]
              have hmd : memNat d (unionSorted [i] [c, d]) = true := by rw [memNat_unionSorted]; simp [memNat]
              have hc' := hall c hmc; have hd' := hall d hmd
              by_cases hcu : c = u
              · subst hcu
                have hdu : (d == c) = false := beq_false_of_ne (by omega)
                simp [hdu] at hd'
                exact hcond ⟨by omega, Or.inr ⟨rfl, hd'⟩⟩
              · have hcu' : (c == u) = false := beq_false_of_ne hcu
                simp [hcu'] at hc'
                by_cases hdu : d = u
                · exact hcond ⟨by omega, Or.inl ⟨hc', hdu⟩⟩
                · have hdu' : (d == u) = false := beq_false_of_ne hdu
                  simp [hdu'] at hd'; omega
            rw [ite_eq_right hno, Int.mul_zero] at h8; omega
      | three _ _ _ => simp [Row3.card] at *
    | two a b =>
      obtain ⟨hab, _⟩ := hI
      cases J with
      | empty =>
        have hUeq : unionSorted [a, b] [] = [a, b] := by
          apply strictlySorted_ext (strictlySorted_unionSorted (by trivial : StrictlySorted [])) (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
          intro z; rw [memNat_unionSorted]; simp [memNat]
        change chiEval (fun x => x == a || x == b) (fun _ => false) _ (unionSorted [a, b] []) = 0
        rw [hUeq]
        have h8 := h8_of (fun x => x == a || x == b) (fun _ => false) [a, b] ⟨hab, trivial⟩
        by_cases huU : memNat u [a, b] = false
        · rw [ite_eq_left huU] at h8; omega
        · rw [ite_eq_right huU] at h8
          have hno : ¬ (∀ x, memNat x [a, b] = true →
              (if x == u then false else (x == a || x == b)) = (if x == u then false else false)) := by
            intro hall
            by_cases hau : a = u
            · have hb := hall b (by simp [memNat]); simp [beq_false_of_ne (by omega : b ≠ u)] at hb
            · have ha := hall a (by simp [memNat]); simp [beq_false_of_ne hau] at ha
          rw [ite_eq_right hno, Int.mul_zero] at h8; omega
      | one j =>
        change chiEval (fun x => x == a || x == b) (fun x => x == j) _ (unionSorted [a, b] [j]) = if j ≠ u ∧ (a = j ∧ b = u ∨ a = u ∧ b = j) then 16 else 0
        by_cases hcond : j ≠ u ∧ ((a = j ∧ b = u) ∨ (a = u ∧ b = j))
        · rw [ite_eq_left hcond]
          rcases hcond with ⟨hju, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hUeq : unionSorted [a, b] [a] = [a, b] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (by trivial : StrictlySorted [a]))
                (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
              intro z; rw [memNat_unionSorted]; simp only [memNat, Bool.or_false]; cases z == a <;> cases z == b <;> rfl
            rw [hUeq]
            have h8 := h8_of (fun x => x == a || x == b) (fun x => x == a) [a, b] ⟨hab, trivial⟩
            have hmem : memNat b [a, b] = true := by simp [memNat]
            have hall : ∀ x, memNat x [a, b] = true →
                (if x == b then false else (x == a || x == b)) = (if x == b then false else x == a) := by
              intro x _; by_cases hxb : x = b <;> simp [hxb]
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_left hall] at h8
            simp [beq_false_of_ne hju, beq_false_of_ne (Ne.symm hju), countBoth] at h8; omega
          · have hUeq : unionSorted [a, b] [b] = [a, b] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (by trivial : StrictlySorted [b]))
                (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
              intro z; rw [memNat_unionSorted]; simp only [memNat, Bool.or_false]; cases z == a <;> cases z == b <;> rfl
            rw [hUeq]
            have h8 := h8_of (fun x => x == a || x == b) (fun x => x == b) [a, b] ⟨hab, trivial⟩
            have hmem : memNat a [a, b] = true := by simp [memNat]
            have hall : ∀ x, memNat x [a, b] = true →
                (if x == a then false else (x == a || x == b)) = (if x == a then false else x == b) := by
              intro x _; by_cases hxa : x = a <;> simp [hxa]
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_left hall] at h8
            simp [beq_false_of_ne hju, beq_false_of_ne (Ne.symm hju), countBoth] at h8; omega
        · rw [ite_eq_right hcond]
          have h8 := h8_of (fun x => x == a || x == b) (fun x => x == j) (unionSorted [a, b] [j]) (strictlySorted_unionSorted (by trivial : StrictlySorted [j]))
          by_cases huU : memNat u (unionSorted [a, b] [j]) = false
          · rw [ite_eq_left huU] at h8; omega
          · rw [ite_eq_right huU] at h8
            have hno : ¬ (∀ x, memNat x (unionSorted [a, b] [j]) = true →
                (if x == u then false else (x == a || x == b)) = (if x == u then false else x == j)) := by
              intro hall
              have hma : memNat a (unionSorted [a, b] [j]) = true := by rw [memNat_unionSorted]; simp [memNat]
              have hmb : memNat b (unionSorted [a, b] [j]) = true := by rw [memNat_unionSorted]; simp [memNat]
              have ha' := hall a hma; have hb' := hall b hmb
              by_cases hau : a = u
              · subst hau
                have hbu : (b == a) = false := beq_false_of_ne (by omega)
                simp [hbu] at hb'
                exact hcond ⟨by omega, Or.inr ⟨rfl, hb'⟩⟩
              · have hau' : (a == u) = false := beq_false_of_ne hau
                simp [hau'] at ha'
                by_cases hbu : b = u
                · exact hcond ⟨by omega, Or.inl ⟨ha', hbu⟩⟩
                · have hbu' : (b == u) = false := beq_false_of_ne hbu
                  simp [hbu'] at hb'; omega
            rw [ite_eq_right hno, Int.mul_zero] at h8; omega
      | two c d =>
        obtain ⟨hcd, _⟩ := hJ
        change chiEval (fun x => x == a || x == b) (fun x => x == c || x == d) _ (unionSorted [a, b] [c, d]) = if a = c ∧ b = d ∧ (a = u ∨ b = u) then 240 else 0
        by_cases hcond : a = c ∧ b = d ∧ (a = u ∨ b = u)
        · rw [ite_eq_left hcond]
          rcases hcond with ⟨rfl, rfl, hau | hbu⟩
          · subst hau
            have hUeq : unionSorted [a, b] [a, b] = [a, b] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [a, b] from ⟨hab, trivial⟩))
                (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
              intro z; rw [memNat_unionSorted]; simp [memNat]
            rw [hUeq]
            have h8 := h8_of (fun x => x == a || x == b) (fun x => x == a || x == b) [a, b] ⟨hab, trivial⟩
            have hmem : memNat a [a, b] = true := by simp [memNat]
            have hall : ∀ x, memNat x [a, b] = true →
                (if x == a then false else (x == a || x == b)) = (if x == a then false else (x == a || x == b)) := fun _ _ => rfl
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_left hall] at h8
            simp [beq_false_of_ne (by omega : b ≠ a), countBoth] at h8; omega
          · subst hbu
            have hUeq : unionSorted [a, b] [a, b] = [a, b] := by
              apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [a, b] from ⟨hab, trivial⟩))
                (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
              intro z; rw [memNat_unionSorted]; simp [memNat]
            rw [hUeq]
            have h8 := h8_of (fun x => x == a || x == b) (fun x => x == a || x == b) [a, b] ⟨hab, trivial⟩
            have hmem : memNat b [a, b] = true := by simp [memNat]
            have hall : ∀ x, memNat x [a, b] = true →
                (if x == b then false else (x == a || x == b)) = (if x == b then false else (x == a || x == b)) := fun _ _ => rfl
            rw [ite_eq_right (by rw [hmem]; decide), ite_eq_left hall] at h8
            simp [beq_false_of_ne (by omega : a ≠ b), countBoth] at h8; omega
        · rw [ite_eq_right hcond]
          have h8 := h8_of (fun x => x == a || x == b) (fun x => x == c || x == d) (unionSorted [a, b] [c, d]) (strictlySorted_unionSorted ⟨hcd, trivial⟩)
          by_cases huU : memNat u (unionSorted [a, b] [c, d]) = false
          · rw [ite_eq_left huU] at h8; omega
          · rw [ite_eq_right huU] at h8
            by_cases heq : a = c ∧ b = d
            · rcases heq with ⟨rfl, rfl⟩
              have hnu : a ≠ u ∧ b ≠ u := by omega
              have hUeq : unionSorted [a, b] [a, b] = [a, b] := by
                apply strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted [a, b] from ⟨hab, trivial⟩))
                  (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
                intro z; rw [memNat_unionSorted]; simp [memNat]
              rw [hUeq] at huU
              simp [memNat, beq_false_of_ne (Ne.symm hnu.1), beq_false_of_ne (Ne.symm hnu.2)] at huU
            · have hno : ¬ (∀ x, memNat x (unionSorted [a, b] [c, d]) = true →
                  (if x == u then false else (x == a || x == b)) = (if x == u then false else (x == c || x == d))) := by
                intro hall
                have hma := hall a (by rw [memNat_unionSorted]; simp [memNat])
                have hmb := hall b (by rw [memNat_unionSorted]; simp [memNat])
                have hmc := hall c (by rw [memNat_unionSorted]; simp [memNat])
                have hmd := hall d (by rw [memNat_unionSorted]; simp [memNat])
                have hma' : a ≠ u → a = c ∨ a = d := fun h => by
                  simp [beq_false_of_ne h] at hma; exact hma
                have hmb' : b ≠ u → b = c ∨ b = d := fun h => by
                  simp [beq_false_of_ne h] at hmb; exact hmb
                have hmc' : c ≠ u → c = a ∨ c = b := fun h => by
                  simp [beq_false_of_ne h] at hmc; exact hmc
                have hmd' : d ≠ u → d = a ∨ d = b := fun h => by
                  simp [beq_false_of_ne h] at hmd; exact hmd
                by_cases hau : a = u <;> by_cases hbu : b = u <;> by_cases hcu : c = u <;> by_cases hdu : d = u <;> grind
              rw [ite_eq_right hno, Int.mul_zero] at h8; omega
      | three _ _ _ => simp [Row3.card] at *
    | three _ _ _ => simp [Row3.card] at *
  -- Now evaluate `sumRows2 N (fun I => sumRows2 N ...)` directly using `heval`!
  rw [sumRows2_congr (fun I hI hIc => sumRows2_congr (fun J hJ hJc => by rw [heval I J hI hJ hIc hJc]))]
  unfold sumRows2; dsimp only
  -- Empty row:
  have hE : W .empty * W .empty * 0 +
      sumRange N (fun j => W .empty * W (.one j) * (if j = u then 1 else 0)) +
      sumPairs N (fun c d => W .empty * W (.two c d) * 0) = W .empty * W (.one u) := by
    have h1 : sumRange N (fun j => W .empty * W (.one j) * (if j = u then 1 else 0)) = W .empty * W (.one u) := by
      have hc : ∀ j, j < N → W .empty * W (.one j) * (if j = u then 1 else 0) =
          if j = u then W .empty * W (.one j) else 0 := fun j _ => by split <;> simp
      rw [sumRange_congr hc, sumRange_single hu]
    rw [Int.mul_zero, Int.zero_add, h1, sumPairs_eq_zero (fun _ _ _ _ => Int.mul_zero _), Int.add_zero]
  -- Helper: `sumPairs N (fun c d => if (c = i ∧ d = u) ∨ (c = u ∧ d = i) then f c d else 0) = f (mkPairRow i u)` for `i ≠ u`!
  have hpair_single : ∀ i : Nat, i < N → i ≠ u → ∀ f : Nat → Nat → Int,
      sumPairs N (fun c d => if (c = i ∧ d = u) ∨ (c = u ∧ d = i) then f c d else 0) =
      if i < u then f i u else f u i := by
    intro i hi hiu f
    by_cases hlt : i < u
    · rw [ite_eq_left hlt]
      have hc : ∀ c d, c < d → d < N →
          (if (c = i ∧ d = u) ∨ (c = u ∧ d = i) then f c d else 0) =
          if c = i ∧ d = u then f c d else 0 := by
        intro c d hcd _
        by_cases h1 : c = i ∧ d = u
        · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
      rw [sumPairs_congr hc, sumPairs_single hlt hu]
    · rw [ite_eq_right hlt]
      have hui : u < i := by omega
      have hc : ∀ c d, c < d → d < N →
          (if (c = i ∧ d = u) ∨ (c = u ∧ d = i) then f c d else 0) =
          if c = u ∧ d = i then f c d else 0 := by
        intro c d hcd _
        by_cases h1 : c = u ∧ d = i
        · rw [ite_eq_left (Or.inr h1), ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
      rw [sumPairs_congr hc, sumPairs_single hui hi]
  -- Singleton rows:
  have hO : sumRange N (fun i =>
      W (.one i) * W .empty * (if i = u then 1 else 0) +
      sumRange N (fun j => W (.one i) * W (.one j) * (if i = u ∧ j = u then 15 else 0)) +
      sumPairs N (fun c d => W (.one i) * W (.two c d) *
        (if i ≠ u ∧ ((c = i ∧ d = u) ∨ (c = u ∧ d = i)) then 16 else 0))) =
      W (.one u) * W .empty + 15 * (W (.one u) * W (.one u)) +
      sumRange N (fun y => if y = u then 0 else 16 * W (.one y) * W (mkPairRow y u)) := by
    rw [sumRange_add_fn, sumRange_add_fn]
    have hO1 : sumRange N (fun i => W (.one i) * W .empty * (if i = u then 1 else 0)) = W (.one u) * W .empty := by
      have hc : ∀ i, i < N → W (.one i) * W .empty * (if i = u then 1 else 0) =
          if i = u then W (.one i) * W .empty else 0 := fun _ _ => by split <;> simp
      rw [sumRange_congr hc, sumRange_single hu]
    have hO2 : sumRange N (fun i => sumRange N (fun j => W (.one i) * W (.one j) * (if i = u ∧ j = u then 15 else 0))) =
        15 * (W (.one u) * W (.one u)) := by
      have hc : ∀ i, i < N → sumRange N (fun j => W (.one i) * W (.one j) * (if i = u ∧ j = u then 15 else 0)) =
          if i = u then 15 * (W (.one u) * W (.one u)) else 0 := by
        intro i _
        by_cases hi : i = u
        · subst hi; rw [ite_eq_left rfl]
          have hc2 : ∀ j, j < N → W (.one i) * W (.one j) * (if i = i ∧ j = i then 15 else 0) =
              if j = i then 15 * (W (.one i) * W (.one j)) else 0 := fun j _ => by
            by_cases hj : j = i <;> simp [hj] <;> ac_rfl
          rw [sumRange_congr hc2, sumRange_single hu]
        · rw [ite_eq_right hi]; exact sumRange_eq_zero (fun _ _ => by simp [hi])
      rw [sumRange_congr hc, sumRange_single hu]
    have hO3 : sumRange N (fun i => sumPairs N (fun c d => W (.one i) * W (.two c d) *
          (if i ≠ u ∧ ((c = i ∧ d = u) ∨ (c = u ∧ d = i)) then 16 else 0))) =
        sumRange N (fun y => if y = u then 0 else 16 * W (.one y) * W (mkPairRow y u)) := by
      apply sumRange_congr; intro y hy
      by_cases hyu : y = u
      · rw [ite_eq_left hyu]; exact sumPairs_eq_zero (fun _ _ _ _ => by simp [hyu])
      · rw [ite_eq_right hyu]
        have hc : ∀ c d, c < d → d < N →
            W (.one y) * W (.two c d) * (if y ≠ u ∧ ((c = y ∧ d = u) ∨ (c = u ∧ d = y)) then 16 else 0) =
            if (c = y ∧ d = u) ∨ (c = u ∧ d = y) then 16 * W (.one y) * W (.two c d) else 0 := by
          intro c d _ _
          by_cases h1 : (c = y ∧ d = u) ∨ (c = u ∧ d = y)
          · rw [ite_eq_left ⟨hyu, h1⟩, ite_eq_left h1]; ac_rfl
          · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right h1, Int.mul_zero]
        rw [sumPairs_congr hc, hpair_single y hy hyu (fun c d => 16 * W (.one y) * W (.two c d))]
        unfold mkPairRow; split <;> rfl
    rw [hO1, hO2, hO3]
  -- Pair rows:
  have hP : sumPairs N (fun a b =>
      W (.two a b) * W .empty * 0 +
      sumRange N (fun j => W (.two a b) * W (.one j) *
        (if j ≠ u ∧ ((a = j ∧ b = u) ∨ (a = u ∧ b = j)) then 16 else 0)) +
      sumPairs N (fun c d => W (.two a b) * W (.two c d) *
        (if a = c ∧ b = d ∧ (a = u ∨ b = u) then 240 else 0))) =
      sumRange N (fun y => if y = u then 0 else
        16 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))) := by
    have hP0 : ∀ a b, a < b → b < N →
        W (.two a b) * W .empty * 0 +
        sumRange N (fun j => W (.two a b) * W (.one j) *
          (if j ≠ u ∧ ((a = j ∧ b = u) ∨ (a = u ∧ b = j)) then 16 else 0)) +
        sumPairs N (fun c d => W (.two a b) * W (.two c d) *
          (if a = c ∧ b = d ∧ (a = u ∨ b = u) then 240 else 0)) =
        (if a = u then 16 * W (.one b) * W (.two a b) + 240 * (W (.two a b) * W (.two a b)) else 0) +
        (if b = u then 16 * W (.one a) * W (.two a b) + 240 * (W (.two a b) * W (.two a b)) else 0) := by
      intro a b hab hb
      have ha : a < N := Nat.lt_trans hab hb
      rw [Int.mul_zero, Int.zero_add]
      have h1 : sumRange N (fun j => W (.two a b) * W (.one j) *
            (if j ≠ u ∧ ((a = j ∧ b = u) ∨ (a = u ∧ b = j)) then 16 else 0)) =
          (if a = u then 16 * W (.one b) * W (.two a b) else 0) +
          (if b = u then 16 * W (.one a) * W (.two a b) else 0) := by
        by_cases hau : a = u
        · subst hau; rw [ite_eq_left rfl, ite_eq_right (by omega : b ≠ a), Int.add_zero]
          have hc : ∀ j, j < N → W (.two a b) * W (.one j) * (if j ≠ a ∧ ((a = j ∧ b = a) ∨ (a = a ∧ b = j)) then 16 else 0) =
              if j = b then 16 * W (.one j) * W (.two a b) else 0 := by
            intro j _; by_cases hjb : j = b
            · subst hjb; rw [ite_eq_left ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩, ite_eq_left rfl]; ac_rfl
            · rw [ite_eq_right (by omega), ite_eq_right hjb, Int.mul_zero]
          rw [sumRange_congr hc, sumRange_single hb]
        · by_cases hbu : b = u
          · subst hbu; rw [ite_eq_right hau, ite_eq_left rfl, Int.zero_add]
            have hc : ∀ j, j < N → W (.two a b) * W (.one j) * (if j ≠ b ∧ ((a = j ∧ b = b) ∨ (a = b ∧ b = j)) then 16 else 0) =
                if j = a then 16 * W (.one j) * W (.two a b) else 0 := by
              intro j _; by_cases hja : j = a
              · subst hja; rw [ite_eq_left ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩, ite_eq_left rfl]; ac_rfl
              · rw [ite_eq_right (by omega), ite_eq_right hja, Int.mul_zero]
            rw [sumRange_congr hc, sumRange_single ha]
          · rw [ite_eq_right hau, ite_eq_right hbu, Int.add_zero]
            exact sumRange_eq_zero (fun _ _ => by rw [ite_eq_right (by omega), Int.mul_zero])
      have h2 : sumPairs N (fun c d => W (.two a b) * W (.two c d) *
            (if a = c ∧ b = d ∧ (a = u ∨ b = u) then 240 else 0)) =
          (if a = u then 240 * (W (.two a b) * W (.two a b)) else 0) +
          (if b = u then 240 * (W (.two a b) * W (.two a b)) else 0) := by
        by_cases hor : a = u ∨ b = u
        · have hc : ∀ c d, c < d → d < N →
              W (.two a b) * W (.two c d) * (if a = c ∧ b = d ∧ (a = u ∨ b = u) then 240 else 0) =
              if c = a ∧ d = b then 240 * (W (.two a b) * W (.two c d)) else 0 := by
            intro c d _ _
            by_cases hcd : c = a ∧ d = b
            · rw [ite_eq_left (show a = c ∧ b = d ∧ (a = u ∨ b = u) from ⟨hcd.1.symm, hcd.2.symm, hor⟩), ite_eq_left hcd]; ac_rfl
            · rw [ite_eq_right (by omega), ite_eq_right hcd, Int.mul_zero]
          rw [sumPairs_congr hc, sumPairs_single hab hb]
          rcases hor with rfl | rfl
          · rw [ite_eq_left rfl, ite_eq_right (by omega), Int.add_zero]
          · rw [ite_eq_right (by omega), ite_eq_left rfl, Int.zero_add]
        · have hna : a ≠ u := fun h => hor (Or.inl h)
          have hnb : b ≠ u := fun h => hor (Or.inr h)
          rw [ite_eq_right hna, ite_eq_right hnb, Int.add_zero]
          exact sumPairs_eq_zero (fun _ _ _ _ => by rw [ite_eq_right (by omega), Int.mul_zero])
      rw [h1, h2]
      by_cases hau : a = u <;> by_cases hbu : b = u <;> simp [hau, hbu] <;> omega
    rw [sumPairs_congr hP0, sumPairs_add_fn]
    -- Evaluate `sumPairs (if a = u then g b)` + `sumPairs (if b = u then g a)` = `sumRange (if y ≠ u then g y)`!
    let g : Nat → Int := fun y => 16 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))
    have hgt : sumPairs N (fun a b => if a = u then 16 * W (.one b) * W (.two a b) + 240 * (W (.two a b) * W (.two a b)) else 0) =
        sumRange N (fun y => if u < y then g y else 0) := by
      unfold sumPairs; apply sumRange_congr; intro y hy
      by_cases huy : u < y
      · rw [ite_eq_left huy]
        have hc : ∀ a, a < y →
            (if a = u then 16 * W (.one y) * W (.two a y) + 240 * (W (.two a y) * W (.two a y)) else 0) =
            if a = u then g y else 0 := by
          intro a _; by_cases hau : a = u
          · subst hau; rw [ite_eq_left rfl, ite_eq_left rfl]
            dsimp only [g, mkPairRow]; rw [ite_eq_right (by omega : ¬ (y < a))]
          · rw [ite_eq_right hau, ite_eq_right hau]
        rw [sumRange_congr hc, sumRange_single huy]
      · rw [ite_eq_right huy]; exact sumRange_eq_zero (fun a ha => ite_eq_right (by omega))
    have hlt : sumPairs N (fun a b => if b = u then 16 * W (.one a) * W (.two a b) + 240 * (W (.two a b) * W (.two a b)) else 0) =
        sumRange N (fun y => if y < u then g y else 0) := by
      unfold sumPairs
      have hc : ∀ b, b < N → sumRange b (fun a => if b = u then 16 * W (.one a) * W (.two a b) + 240 * (W (.two a b) * W (.two a b)) else 0) =
          if b = u then sumRange u g else 0 := by
        intro b _; by_cases hbu : b = u
        · subst hbu; rw [ite_eq_left rfl]
          apply sumRange_congr; intro y hy; rw [ite_eq_left rfl]
          dsimp only [g, mkPairRow]; rw [ite_eq_left hy]
        · rw [ite_eq_right hbu]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hbu)
      rw [sumRange_congr hc, sumRange_single hu, ← sumRange_lt_eq (Nat.le_of_lt hu)]
    rw [hgt, hlt, ← sumRange_add_fn]
    apply sumRange_congr; intro y _
    by_cases hyu : y = u
    · rw [ite_eq_left hyu, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right hyu]
      by_cases hlt' : y < u
      · rw [ite_eq_right (by omega), ite_eq_left hlt', Int.zero_add]
      · rw [ite_eq_left (by omega), ite_eq_right hlt', Int.add_zero]
  rw [hE, hO, hP]
  have hcomb : sumRange N (fun y => if y = u then 0 else 16 * W (.one y) * W (mkPairRow y u)) +
      sumRange N (fun y => if y = u then 0 else 16 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))) =
      sumRange N (fun y => if y = u then 0 else 32 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))) := by
    rw [← sumRange_add_fn]; apply sumRange_congr; intro y _
    by_cases hyu : y = u <;> simp [hyu] <;> grind
  grind

/-! ## Section 4. Exact 10-Square + 5-Square Positivity of `gPos(S) = 77 - 32 |S ∩ e|` -/

private theorem block11_sos_nonneg (w0 w1 w2 w3 w4 w12 w13 w14 w23 w24 w34 : Int) :
    0 ≤ 77 * (w0 * w0)
      - 64 * w0 * (w1 + w2 + w3 + w4)
      + 752 * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4)
      - 1024 * (w12 * (w1 + w2) + w13 * (w1 + w3) + w14 * (w1 + w4) +
                w23 * (w2 + w3) + w24 * (w2 + w4) + w34 * (w3 + w4))
      + 4352 * (w12 * w12 + w13 * w13 + w14 * w14 + w23 * w23 + w24 * w24 + w34 * w34) := by
  have h17 :
      17 * (77 * (w0 * w0)
        - 64 * w0 * (w1 + w2 + w3 + w4)
        + 752 * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4)
        - 1024 * (w12 * (w1 + w2) + w13 * (w1 + w3) + w14 * (w1 + w4) +
                  w23 * (w2 + w3) + w24 * (w2 + w4) + w34 * (w3 + w4))
        + 4352 * (w12 * w12 + w13 * w13 + w14 * w14 + w23 * w23 + w24 * w24 + w34 * w34)) =
      256 * ((17 * w12 - 2 * w1 - 2 * w2) * (17 * w12 - 2 * w1 - 2 * w2) +
             (17 * w13 - 2 * w1 - 2 * w3) * (17 * w13 - 2 * w1 - 2 * w3) +
             (17 * w14 - 2 * w1 - 2 * w4) * (17 * w14 - 2 * w1 - 2 * w4) +
             (17 * w23 - 2 * w2 - 2 * w3) * (17 * w23 - 2 * w2 - 2 * w3) +
             (17 * w24 - 2 * w2 - 2 * w4) * (17 * w24 - 2 * w2 - 2 * w4) +
             (17 * w34 - 2 * w3 - 2 * w4) * (17 * w34 - 2 * w3 - 2 * w4))
      + 1024 * ((w1 - w2) * (w1 - w2) + (w1 - w3) * (w1 - w3) + (w1 - w4) * (w1 - w4) +
                (w2 - w3) * (w2 - w3) + (w2 - w4) * (w2 - w4) + (w3 - w4) * (w3 - w4))
      + ((16 * w0 - 34 * w1) * (16 * w0 - 34 * w1) +
         (16 * w0 - 34 * w2) * (16 * w0 - 34 * w2) +
         (16 * w0 - 34 * w3) * (16 * w0 - 34 * w3) +
         (16 * w0 - 34 * w4) * (16 * w0 - 34 * w4))
      + 285 * (w0 * w0)
      + 5484 * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4) := by
    grind
  have s1 := sq_nonneg (17 * w12 - 2 * w1 - 2 * w2); have s2 := sq_nonneg (17 * w13 - 2 * w1 - 2 * w3)
  have s3 := sq_nonneg (17 * w14 - 2 * w1 - 2 * w4); have s4 := sq_nonneg (17 * w23 - 2 * w2 - 2 * w3)
  have s5 := sq_nonneg (17 * w24 - 2 * w2 - 2 * w4); have s6 := sq_nonneg (17 * w34 - 2 * w3 - 2 * w4)
  have d1 := sq_nonneg (w1 - w2); have d2 := sq_nonneg (w1 - w3); have d3 := sq_nonneg (w1 - w4)
  have d4 := sq_nonneg (w2 - w3); have d5 := sq_nonneg (w2 - w4); have d6 := sq_nonneg (w3 - w4)
  have a1 := sq_nonneg (16 * w0 - 34 * w1); have a2 := sq_nonneg (16 * w0 - 34 * w2)
  have a3 := sq_nonneg (16 * w0 - 34 * w3); have a4 := sq_nonneg (16 * w0 - 34 * w4)
  have q0 := sq_nonneg w0; have q1 := sq_nonneg w1; have q2 := sq_nonneg w2
  have q3 := sq_nonneg w3; have q4 := sq_nonneg w4
  omega

private theorem block5_sos_nonneg (w0 w1 w2 w3 w4 : Int) :
    0 ≤ 77 * (w0 * w0) - 64 * w0 * (w1 + w2 + w3 + w4) +
        752 * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4) := by
  have h752 :
      752 * (77 * (w0 * w0) - 64 * w0 * (w1 + w2 + w3 + w4) +
             752 * (w1 * w1 + w2 * w2 + w3 * w3 + w4 * w4)) =
      53808 * (w0 * w0) +
      (752 * w1 - 32 * w0) * (752 * w1 - 32 * w0) +
      (752 * w2 - 32 * w0) * (752 * w2 - 32 * w0) +
      (752 * w3 - 32 * w0) * (752 * w3 - 32 * w0) +
      (752 * w4 - 32 * w0) * (752 * w4 - 32 * w0) := by
    grind
  have q0 := sq_nonneg w0
  have s1 := sq_nonneg (752 * w1 - 32 * w0); have s2 := sq_nonneg (752 * w2 - 32 * w0)
  have s3 := sq_nonneg (752 * w3 - 32 * w0); have s4 := sq_nonneg (752 * w4 - 32 * w0)
  omega

private theorem sumRange_split4 {N a0 a1 a2 a3 : Nat}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h3N : a3 < N) (f : Nat → Int) :
    sumRange N f = f a0 + f a1 + f a2 + f a3 +
      sumRange N (fun x => if x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 then 0 else f x) := by
  have h0N : a0 < N := by omega
  have h1N : a1 < N := by omega
  have h2N : a2 < N := by omega
  have hrew : ∀ x, x < N → f x =
      (if x = a0 then f x else 0) + (if x = a1 then f x else 0) +
      (if x = a2 then f x else 0) + (if x = a3 then f x else 0) +
      (if x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 then 0 else f x) := by
    intro x _
    by_cases c0 : x = a0
    · rw [c0]; simp [show a0 ≠ a1 by omega, show a0 ≠ a2 by omega, show a0 ≠ a3 by omega]
    · by_cases c1 : x = a1
      · rw [c1]; simp [show a1 ≠ a0 by omega, show a1 ≠ a2 by omega, show a1 ≠ a3 by omega]
      · by_cases c2 : x = a2
        · rw [c2]; simp [show a2 ≠ a0 by omega, show a2 ≠ a1 by omega, show a2 ≠ a3 by omega]
        · by_cases c3 : x = a3
          · rw [c3]; simp [show a3 ≠ a0 by omega, show a3 ≠ a1 by omega, show a3 ≠ a2 by omega]
          · simp [c0, c1, c2, c3]
  rw [sumRange_congr hrew, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_single h0N, sumRange_single h1N, sumRange_single h2N, sumRange_single h3N]

/-- **EXACT POSITIVITY OF `gPos(S) = 77 - 32 |S ∩ e|` FOR EVERY `N` AND EVERY 4-ELEMENT `e ⊆ [0, N)`!** -/
theorem quad2_gPos_nonneg {N a0 a1 a2 a3 : Nat}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h3N : a3 < N) (W : Row3 → Int) :
    0 ≤ sumRows2 N (fun I => sumRows2 N (fun J =>
      W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gPos a0 a1 a2 a3) (unionRow3 I J))) := by
  have h0N : a0 < N := by omega
  have h1N : a1 < N := by omega
  have h2N : a2 < N := by omega
  -- Expand `gPos` by linearity into `77 * const - 32 * (S_a0 + S_a1 + S_a2 + S_a3)`!
  have hchi_exp : ∀ I J : Row3,
      chiEval (fun x => I.mem x) (fun x => J.mem x) (gPos a0 a1 a2 a3) (unionRow3 I J) =
      chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => 77) (unionRow3 I J)
      - 32 * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a0 S = true)) (unionRow3 I J)
      - 32 * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a1 S = true)) (unionRow3 I J)
      - 32 * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a2 S = true)) (unionRow3 I J)
      - 32 * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a3 S = true)) (unionRow3 I J) := by
    intro I J
    have hf : ∀ S, gPos a0 a1 a2 a3 S =
        77 + (-32) * bInt (memNat a0 S = true) + (-32) * bInt (memNat a1 S = true) +
             (-32) * bInt (memNat a2 S = true) + (-32) * bInt (memNat a3 S = true) := by
      intro S; unfold gPos; omega
    rw [chiEval_congr_pred (fun _ _ => rfl) (fun _ _ => rfl) hf,
        chiEval_add, chiEval_add, chiEval_add, chiEval_add,
        chiEval_mul_const, chiEval_mul_const, chiEval_mul_const, chiEval_mul_const]; omega
  have hdiag77 : sumRows2 N (fun I => sumRows2 N (fun J =>
      W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => 77) (unionRow3 I J))) =
      77 * (W .empty * W .empty) +
      1232 * sumRange N (fun i => W (.one i) * W (.one i)) +
      19712 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
    rw [sumRows2_congr (fun I hI hIc => sumRows2_congr (fun J hJ _ => congrArg (W I * W J * ·) (chiEval_const_row 77 hI hJ hIc)))]
    unfold sumRows2; dsimp only [diagRow2Scale]
    have hE : W .empty * W .empty * 77 + sumRange N (fun j => W .empty * W (.one j) * 0) +
        sumPairs N (fun c d => W .empty * W (.two c d) * 0) = 77 * (W .empty * W .empty) := by
      rw [sumRange_eq_zero (fun _ _ => Int.mul_zero _), sumPairs_eq_zero (fun _ _ _ _ => Int.mul_zero _)]; ac_rfl
    have hO : sumRange N (fun i =>
        W (.one i) * W .empty * 0 +
        sumRange N (fun j => W (.one i) * W (.one j) * (if Row3.one i = Row3.one j then 16 * 77 else 0)) +
        sumPairs N (fun c d => W (.one i) * W (.two c d) * 0)) =
        1232 * sumRange N (fun i => W (.one i) * W (.one i)) := by
      rw [← sumRange_mul_left]; apply sumRange_congr; intro i hi
      rw [Int.mul_zero, Int.zero_add, sumPairs_eq_zero (fun _ _ _ _ => Int.mul_zero _), Int.add_zero]
      have hc : ∀ j, j < N → W (.one i) * W (.one j) * (if Row3.one i = Row3.one j then 16 * 77 else 0) =
          if j = i then 1232 * (W (.one i) * W (.one j)) else 0 := by
        intro j _; by_cases hji : j = i
        · subst hji; simp; ac_rfl
        · have hne : Row3.one i ≠ Row3.one j := fun h => by cases h; exact hji rfl
          rw [ite_eq_right hne, ite_eq_right hji, Int.mul_zero]
      rw [sumRange_congr hc, sumRange_single hi]
    have hP : sumPairs N (fun a b =>
        W (.two a b) * W .empty * 0 +
        sumRange N (fun j => W (.two a b) * W (.one j) * 0) +
        sumPairs N (fun c d => W (.two a b) * W (.two c d) * (if Row3.two a b = Row3.two c d then 256 * 77 else 0))) =
        19712 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
      rw [← sumPairs_mul_left]; apply sumPairs_congr; intro a b hab hb
      rw [Int.mul_zero, Int.zero_add, sumRange_eq_zero (fun _ _ => Int.mul_zero _), Int.zero_add]
      have hc : ∀ c d, c < d → d < N →
          W (.two a b) * W (.two c d) * (if Row3.two a b = Row3.two c d then 256 * 77 else 0) =
          if c = a ∧ d = b then 19712 * (W (.two a b) * W (.two c d)) else 0 := by
        intro c d _ _; by_cases hcd : c = a ∧ d = b
        · rcases hcd with ⟨rfl, rfl⟩; simp; ac_rfl
        · have hne : Row3.two a b ≠ Row3.two c d := fun h => by cases h; exact hcd ⟨rfl, rfl⟩
          rw [ite_eq_right hne, ite_eq_right hcd, Int.mul_zero]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    have hE1 : W .empty * W .empty * (if Row3.empty = Row3.empty then 77 else 0) +
        sumRange N (fun j => W .empty * W (.one j) * (if Row3.empty = Row3.one j then 77 else 0)) +
        sumPairs N (fun c d => W .empty * W (.two c d) * (if Row3.empty = Row3.two c d then 77 else 0)) =
        77 * (W .empty * W .empty) := by simpa using hE
    have hO1 : sumRange N (fun i =>
        W (.one i) * W .empty * (if Row3.one i = Row3.empty then 16 * 77 else 0) +
        sumRange N (fun j => W (.one i) * W (.one j) * (if Row3.one i = Row3.one j then 16 * 77 else 0)) +
        sumPairs N (fun c d => W (.one i) * W (.two c d) * (if Row3.one i = Row3.two c d then 16 * 77 else 0))) =
        1232 * sumRange N (fun i => W (.one i) * W (.one i)) := by simpa using hO
    have hP1 : sumPairs N (fun a b =>
        W (.two a b) * W .empty * (if Row3.two a b = Row3.empty then 256 * 77 else 0) +
        sumRange N (fun j => W (.two a b) * W (.one j) * (if Row3.two a b = Row3.one j then 256 * 77 else 0)) +
        sumPairs N (fun c d => W (.two a b) * W (.two c d) * (if Row3.two a b = Row3.two c d then 256 * 77 else 0))) =
        19712 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by simpa using hP
    rw [hE1, hO1, hP1]
  -- Split `sumRows2` of `gPos` linearly:
  have hlin :
      sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gPos a0 a1 a2 a3) (unionRow3 I J))) =
      sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => 77) (unionRow3 I J)))
      - 32 * sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a0 S = true)) (unionRow3 I J)))
      - 32 * sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a1 S = true)) (unionRow3 I J)))
      - 32 * sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a2 S = true)) (unionRow3 I J)))
      - 32 * sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a3 S = true)) (unionRow3 I J))) := by
    have hpt : ∀ I J : Row3,
        W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gPos a0 a1 a2 a3) (unionRow3 I J) =
        W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => 77) (unionRow3 I J)
        - 32 * (W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a0 S = true)) (unionRow3 I J))
        - 32 * (W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a1 S = true)) (unionRow3 I J))
        - 32 * (W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a2 S = true)) (unionRow3 I J))
        - 32 * (W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => bInt (memNat a3 S = true)) (unionRow3 I J)) := by
      intro I J; rw [hchi_exp I J]; repeat rw [Int.mul_sub]
      have a : ∀ x : Int, W I * W J * (32 * x) = 32 * (W I * W J * x) := fun _ => by ac_rfl
      rw [a, a, a, a]
    rw [sumRows2_congr (fun I _ _ => sumRows2_congr (fun J _ _ => hpt I J))]
    repeat (rw [sumRows2_congr (fun _ _ _ => sumRows2_sub N _ _), sumRows2_sub])
    repeat (rw [sumRows2_congr (fun _ _ _ => sumRows2_mul_left N 32 _), sumRows2_mul_left])
  rw [hlin, hdiag77, quad2_mem_vertex_eq h0N W, quad2_mem_vertex_eq h1N W,
      quad2_mem_vertex_eq h2N W, quad2_mem_vertex_eq h3N W]
  -- Split `sumPairs N (fun a b => W (.two a b)^2)` into: (6 pairs inside e) + (4 sums of y ∉ e paired with e) + (pairs outside e)!
  let inEv : Nat → Prop := fun x => x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3
  have hpairs_split :
      sumPairs N (fun a b => W (.two a b) * W (.two a b)) =
      (W (.two a0 a1) * W (.two a0 a1) + W (.two a0 a2) * W (.two a0 a2) + W (.two a0 a3) * W (.two a0 a3) +
       W (.two a1 a2) * W (.two a1 a2) + W (.two a1 a3) * W (.two a1 a3) + W (.two a2 a3) * W (.two a2 a3))
      + sumRange N (fun y => if inEv y then 0 else
          W (mkPairRow y a0) * W (mkPairRow y a0) + W (mkPairRow y a1) * W (mkPairRow y a1) +
          W (mkPairRow y a2) * W (mkPairRow y a2) + W (mkPairRow y a3) * W (mkPairRow y a3))
      + sumPairs N (fun a b => if inEv a ∨ inEv b then 0 else W (.two a b) * W (.two a b)) := by
    have hmix : ∀ u : Nat, u < N → inEv u →
        sumPairs N (fun a b => if (a = u ∧ ¬ inEv b) ∨ (b = u ∧ ¬ inEv a) then W (.two a b) * W (.two a b) else 0) =
        sumRange N (fun y => if inEv y then 0 else W (mkPairRow y u) * W (mkPairRow y u)) := by
      intro u hu hu_in
      have hsp : ∀ a b, a < b → b < N →
          (if (a = u ∧ ¬ inEv b) ∨ (b = u ∧ ¬ inEv a) then W (.two a b) * W (.two a b) else 0) =
          (if a = u ∧ ¬ inEv b then W (.two a b) * W (.two a b) else 0) +
          (if b = u ∧ ¬ inEv a then W (.two a b) * W (.two a b) else 0) := by
        intro a b hab _; by_cases h1 : a = u ∧ ¬ inEv b <;> by_cases h2 : b = u ∧ ¬ inEv a
        · omega
        · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, Int.add_zero]
        · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, Int.zero_add]
        · rw [ite_eq_right (fun h => h.elim h1 h2), ite_eq_right h1, ite_eq_right h2, Int.add_zero]
      rw [sumPairs_congr hsp, sumPairs_add_fn]
      have h1 : sumPairs N (fun a b => if a = u ∧ ¬ inEv b then W (.two a b) * W (.two a b) else 0) =
          sumRange N (fun y => if u < y then (if inEv y then 0 else W (mkPairRow y u) * W (mkPairRow y u)) else 0) := by
        unfold sumPairs; apply sumRange_congr; intro y _
        by_cases huy : u < y
        · rw [ite_eq_left huy]
          have hc : ∀ a, a < y → (if a = u ∧ ¬ inEv y then W (.two a y) * W (.two a y) else 0) =
              if a = u then (if inEv y then 0 else W (mkPairRow y u) * W (mkPairRow y u)) else 0 := by
            intro a _; by_cases hau : a = u
            · subst hau; by_cases hy : inEv y
              · simp [hy]
              · simp only [hy, not_false_eq_true, and_self, ite_true, ite_false]
                unfold mkPairRow; rw [ite_eq_right (by omega : ¬ (y < a))]
            · simp [hau]
          rw [sumRange_congr hc, sumRange_single huy]
        · rw [ite_eq_right huy]; exact sumRange_eq_zero (fun a ha => by simp [show a ≠ u by omega])
      have h2 : sumPairs N (fun a b => if b = u ∧ ¬ inEv a then W (.two a b) * W (.two a b) else 0) =
          sumRange N (fun y => if y < u then (if inEv y then 0 else W (mkPairRow y u) * W (mkPairRow y u)) else 0) := by
        unfold sumPairs
        have hc : ∀ b, b < N →
            sumRange b (fun a => if b = u ∧ ¬ inEv a then W (.two a b) * W (.two a b) else 0) =
            if b = u then sumRange u (fun y => if inEv y then 0 else W (mkPairRow y u) * W (mkPairRow y u)) else 0 := by
          intro b _; by_cases hbu : b = u
          · subst hbu; rw [ite_eq_left rfl]; apply sumRange_congr; intro y hy
            by_cases hy' : inEv y
            · simp [hy']
            · simp only [hy', not_false_eq_true, and_self, ite_true, ite_false]
              unfold mkPairRow; rw [ite_eq_left hy]
          · rw [ite_eq_right hbu]; exact sumRange_eq_zero (fun _ _ => by simp [hbu])
        rw [sumRange_congr hc, sumRange_single hu, ← sumRange_lt_eq (Nat.le_of_lt hu)]
      rw [h1, h2, ← sumRange_add_fn]
      apply sumRange_congr; intro y _
      by_cases hyu : y = u
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), Int.add_zero, ite_eq_left (hyu ▸ hu_in)]
      · by_cases hlt : y < u
        · rw [ite_eq_right (by omega), ite_eq_left hlt, Int.zero_add]
        · rw [ite_eq_left (by omega), ite_eq_right hlt, Int.add_zero]
    have hpt : ∀ a b, a < b → b < N →
        W (.two a b) * W (.two a b) =
        (if a = a0 ∧ b = a1 then W (.two a b) * W (.two a b) else 0) +
        (if a = a0 ∧ b = a2 then W (.two a b) * W (.two a b) else 0) +
        (if a = a0 ∧ b = a3 then W (.two a b) * W (.two a b) else 0) +
        (if a = a1 ∧ b = a2 then W (.two a b) * W (.two a b) else 0) +
        (if a = a1 ∧ b = a3 then W (.two a b) * W (.two a b) else 0) +
        (if a = a2 ∧ b = a3 then W (.two a b) * W (.two a b) else 0) +
        (if (a = a0 ∧ ¬ inEv b) ∨ (b = a0 ∧ ¬ inEv a) then W (.two a b) * W (.two a b) else 0) +
        (if (a = a1 ∧ ¬ inEv b) ∨ (b = a1 ∧ ¬ inEv a) then W (.two a b) * W (.two a b) else 0) +
        (if (a = a2 ∧ ¬ inEv b) ∨ (b = a2 ∧ ¬ inEv a) then W (.two a b) * W (.two a b) else 0) +
        (if (a = a3 ∧ ¬ inEv b) ∨ (b = a3 ∧ ¬ inEv a) then W (.two a b) * W (.two a b) else 0) +
        (if inEv a ∨ inEv b then 0 else W (.two a b) * W (.two a b)) := by
      intro a b hab _
      dsimp only [inEv]
      by_cases ha0 : a = a0 <;> by_cases ha1 : a = a1 <;> by_cases ha2 : a = a2 <;> by_cases ha3 : a = a3 <;>
      by_cases hb0 : b = a0 <;> by_cases hb1 : b = a1 <;> by_cases hb2 : b = a2 <;> by_cases hb3 : b = a3 <;>
      simp_all <;> omega
    rw [sumPairs_congr hpt]
    repeat rw [sumPairs_add_fn]
    rw [sumPairs_single h01 h1N, sumPairs_single (by omega : a0 < a2) h2N,
        sumPairs_single (by omega : a0 < a3) h3N, sumPairs_single h12 h2N,
        sumPairs_single (by omega : a1 < a3) h3N, sumPairs_single h23 h3N,
        hmix a0 h0N (Or.inl rfl), hmix a1 h1N (Or.inr (Or.inl rfl)),
        hmix a2 h2N (Or.inr (Or.inr (Or.inl rfl))), hmix a3 h3N (Or.inr (Or.inr (Or.inr rfl)))]
    have h4sum :
        sumRange N (fun y => if inEv y then 0 else W (mkPairRow y a0) * W (mkPairRow y a0)) +
        sumRange N (fun y => if inEv y then 0 else W (mkPairRow y a1) * W (mkPairRow y a1)) +
        sumRange N (fun y => if inEv y then 0 else W (mkPairRow y a2) * W (mkPairRow y a2)) +
        sumRange N (fun y => if inEv y then 0 else W (mkPairRow y a3) * W (mkPairRow y a3)) =
        sumRange N (fun y => if inEv y then 0 else
          W (mkPairRow y a0) * W (mkPairRow y a0) + W (mkPairRow y a1) * W (mkPairRow y a1) +
          W (mkPairRow y a2) * W (mkPairRow y a2) + W (mkPairRow y a3) * W (mkPairRow y a3)) := by
      rw [← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro y _; by_cases hy : inEv y <;> simp [hy]
    omega
  have hS_split : ∀ u : Nat, inEv u →
      sumRange N (fun y => if y = u then 0 else 32 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))) =
      (if a0 = u then 0 else 32 * W (.one a0) * W (mkPairRow a0 u) + 240 * (W (mkPairRow a0 u) * W (mkPairRow a0 u))) +
      (if a1 = u then 0 else 32 * W (.one a1) * W (mkPairRow a1 u) + 240 * (W (mkPairRow a1 u) * W (mkPairRow a1 u))) +
      (if a2 = u then 0 else 32 * W (.one a2) * W (mkPairRow a2 u) + 240 * (W (mkPairRow a2 u) * W (mkPairRow a2 u))) +
      (if a3 = u then 0 else 32 * W (.one a3) * W (mkPairRow a3 u) + 240 * (W (mkPairRow a3 u) * W (mkPairRow a3 u))) +
      sumRange N (fun y => if inEv y then 0 else
        32 * W (.one y) * W (mkPairRow y u) + 240 * (W (mkPairRow y u) * W (mkPairRow y u))) := by
    intro u hu_in
    rw [sumRange_split4 h01 h12 h23 h3N]
    congr 1; apply sumRange_congr; intro y _
    dsimp only [inEv] at hu_in ⊢
    by_cases hy : y = a0 ∨ y = a1 ∨ y = a2 ∨ y = a3
    · rw [ite_eq_left hy, ite_eq_left hy]
    · rw [ite_eq_right hy, ite_eq_right hy]
      have hyu : y ≠ u := fun h => hy (h ▸ hu_in)
      rw [ite_eq_right hyu]
  rw [sumRange_split4 h01 h12 h23 h3N (fun i => W (.one i) * W (.one i)), hpairs_split,
      hS_split a0 (Or.inl rfl), hS_split a1 (Or.inr (Or.inl rfl)),
      hS_split a2 (Or.inr (Or.inr (Or.inl rfl))), hS_split a3 (Or.inr (Or.inr (Or.inr rfl)))]
  -- Simplify `mkPairRow ai aj` using `h01, h12, h23`!
  have mp01 : mkPairRow a0 a1 = .two a0 a1 := by unfold mkPairRow; rw [ite_eq_left h01]
  have mp10 : mkPairRow a1 a0 = .two a0 a1 := by unfold mkPairRow; rw [ite_eq_right (by omega)]
  have mp02 : mkPairRow a0 a2 = .two a0 a2 := by unfold mkPairRow; rw [ite_eq_left (by omega)]
  have mp20 : mkPairRow a2 a0 = .two a0 a2 := by unfold mkPairRow; rw [ite_eq_right (by omega)]
  have mp03 : mkPairRow a0 a3 = .two a0 a3 := by unfold mkPairRow; rw [ite_eq_left (by omega)]
  have mp30 : mkPairRow a3 a0 = .two a0 a3 := by unfold mkPairRow; rw [ite_eq_right (by omega)]
  have mp12 : mkPairRow a1 a2 = .two a1 a2 := by unfold mkPairRow; rw [ite_eq_left h12]
  have mp21 : mkPairRow a2 a1 = .two a1 a2 := by unfold mkPairRow; rw [ite_eq_right (by omega)]
  have mp13 : mkPairRow a1 a3 = .two a1 a3 := by unfold mkPairRow; rw [ite_eq_left (by omega)]
  have mp31 : mkPairRow a3 a1 = .two a1 a3 := by unfold mkPairRow; rw [ite_eq_right (by omega)]
  have mp23 : mkPairRow a2 a3 = .two a2 a3 := by unfold mkPairRow; rw [ite_eq_left h23]
  have mp32 : mkPairRow a3 a2 = .two a2 a3 := by unfold mkPairRow; rw [ite_eq_right (by omega)]
  simp only [show a0 ≠ a1 by omega, show a1 ≠ a0 by omega, show a0 ≠ a2 by omega, show a2 ≠ a0 by omega,
             show a0 ≠ a3 by omega, show a3 ≠ a0 by omega, show a1 ≠ a2 by omega, show a2 ≠ a1 by omega,
             show a1 ≠ a3 by omega, show a3 ≠ a1 by omega, show a2 ≠ a3 by omega, show a3 ≠ a2 by omega,
             ite_true, ite_false, mp01, mp10, mp02, mp20, mp03, mp30, mp12, mp21, mp13, mp31, mp23, mp32]
  -- Assemble the 3 non-negative blocks: `B11` + `16 * ∑_{y ∉ e} B5(y)` + `19712 * ∑_{a,b ∉ e} W_{ab}^2`!
  have hB11 := block11_sos_nonneg (W .empty) (W (.one a0)) (W (.one a1)) (W (.one a2)) (W (.one a3))
    (W (.two a0 a1)) (W (.two a0 a2)) (W (.two a0 a3)) (W (.two a1 a2)) (W (.two a1 a3)) (W (.two a2 a3))
  have hB5_sum : 0 ≤ 16 * sumRange N (fun y => if inEv y then 0 else
      77 * (W (.one y) * W (.one y))
      - 64 * W (.one y) * (W (mkPairRow y a0) + W (mkPairRow y a1) + W (mkPairRow y a2) + W (mkPairRow y a3))
      + 752 * (W (mkPairRow y a0) * W (mkPairRow y a0) + W (mkPairRow y a1) * W (mkPairRow y a1) +
               W (mkPairRow y a2) * W (mkPairRow y a2) + W (mkPairRow y a3) * W (mkPairRow y a3))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun y _ => by
      by_cases hy : inEv y
      · rw [ite_eq_left hy]; exact Int.le_refl 0
      · rw [ite_eq_right hy]; exact block5_sos_nonneg _ _ _ _ _))
  have hB5_eq :
      16 * sumRange N (fun y => if inEv y then 0 else
        77 * (W (.one y) * W (.one y))
        - 64 * W (.one y) * (W (mkPairRow y a0) + W (mkPairRow y a1) + W (mkPairRow y a2) + W (mkPairRow y a3))
        + 752 * (W (mkPairRow y a0) * W (mkPairRow y a0) + W (mkPairRow y a1) * W (mkPairRow y a1) +
                 W (mkPairRow y a2) * W (mkPairRow y a2) + W (mkPairRow y a3) * W (mkPairRow y a3))) =
      1232 * sumRange N (fun y => if inEv y then 0 else W (.one y) * W (.one y))
      + 19712 * sumRange N (fun y => if inEv y then 0 else
          W (mkPairRow y a0) * W (mkPairRow y a0) + W (mkPairRow y a1) * W (mkPairRow y a1) +
          W (mkPairRow y a2) * W (mkPairRow y a2) + W (mkPairRow y a3) * W (mkPairRow y a3))
      - 32 * sumRange N (fun y => if inEv y then 0 else
          32 * W (.one y) * W (mkPairRow y a0) + 240 * (W (mkPairRow y a0) * W (mkPairRow y a0)))
      - 32 * sumRange N (fun y => if inEv y then 0 else
          32 * W (.one y) * W (mkPairRow y a1) + 240 * (W (mkPairRow y a1) * W (mkPairRow y a1)))
      - 32 * sumRange N (fun y => if inEv y then 0 else
          32 * W (.one y) * W (mkPairRow y a2) + 240 * (W (mkPairRow y a2) * W (mkPairRow y a2)))
      - 32 * sumRange N (fun y => if inEv y then 0 else
          32 * W (.one y) * W (mkPairRow y a3) + 240 * (W (mkPairRow y a3) * W (mkPairRow y a3))) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_add_fn, ← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_sub_fn]
    apply sumRange_congr; intro y _
    by_cases hy : inEv y
    · simp [hy]
    · simp only [hy, ite_false]; grind
  have hOut2 : 0 ≤ 19712 * sumPairs N (fun a b => if inEv a ∨ inEv b then 0 else W (.two a b) * W (.two a b)) :=
    Int.mul_nonneg (by decide) (sumPairs_nonneg (fun a b _ _ => by split; exact Int.le_refl 0; exact sq_nonneg _))
  -- Notice the `inEv` in `sumRange_split4` is definitionally `fun x => x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3`:
  have hB11_eq :
      77 * (W .empty * W .empty)
      + 1232 * (W (.one a0) * W (.one a0) + W (.one a1) * W (.one a1) + W (.one a2) * W (.one a2) + W (.one a3) * W (.one a3))
      + 19712 * (W (.two a0 a1) * W (.two a0 a1) + W (.two a0 a2) * W (.two a0 a2) + W (.two a0 a3) * W (.two a0 a3) +
                 W (.two a1 a2) * W (.two a1 a2) + W (.two a1 a3) * W (.two a1 a3) + W (.two a2 a3) * W (.two a2 a3))
      - 32 * (2 * W .empty * W (.one a0) + 15 * (W (.one a0) * W (.one a0)) +
              (0 + (32 * W (.one a1) * W (.two a0 a1) + 240 * (W (.two a0 a1) * W (.two a0 a1))) +
               (32 * W (.one a2) * W (.two a0 a2) + 240 * (W (.two a0 a2) * W (.two a0 a2))) +
               (32 * W (.one a3) * W (.two a0 a3) + 240 * (W (.two a0 a3) * W (.two a0 a3)))))
      - 32 * (2 * W .empty * W (.one a1) + 15 * (W (.one a1) * W (.one a1)) +
              ((32 * W (.one a0) * W (.two a0 a1) + 240 * (W (.two a0 a1) * W (.two a0 a1))) + 0 +
               (32 * W (.one a2) * W (.two a1 a2) + 240 * (W (.two a1 a2) * W (.two a1 a2))) +
               (32 * W (.one a3) * W (.two a1 a3) + 240 * (W (.two a1 a3) * W (.two a1 a3)))))
      - 32 * (2 * W .empty * W (.one a2) + 15 * (W (.one a2) * W (.one a2)) +
              ((32 * W (.one a0) * W (.two a0 a2) + 240 * (W (.two a0 a2) * W (.two a0 a2))) +
               (32 * W (.one a1) * W (.two a1 a2) + 240 * (W (.two a1 a2) * W (.two a1 a2))) + 0 +
               (32 * W (.one a3) * W (.two a2 a3) + 240 * (W (.two a2 a3) * W (.two a2 a3)))))
      - 32 * (2 * W .empty * W (.one a3) + 15 * (W (.one a3) * W (.one a3)) +
              ((32 * W (.one a0) * W (.two a0 a3) + 240 * (W (.two a0 a3) * W (.two a0 a3))) +
               (32 * W (.one a1) * W (.two a1 a3) + 240 * (W (.two a1 a3) * W (.two a1 a3))) +
               (32 * W (.one a2) * W (.two a2 a3) + 240 * (W (.two a2 a3) * W (.two a2 a3))) + 0)) =
      77 * (W .empty * W .empty)
      - 64 * W .empty * (W (.one a0) + W (.one a1) + W (.one a2) + W (.one a3))
      + 752 * (W (.one a0) * W (.one a0) + W (.one a1) * W (.one a1) + W (.one a2) * W (.one a2) + W (.one a3) * W (.one a3))
      - 1024 * (W (.two a0 a1) * (W (.one a0) + W (.one a1)) + W (.two a0 a2) * (W (.one a0) + W (.one a2)) +
                W (.two a0 a3) * (W (.one a0) + W (.one a3)) + W (.two a1 a2) * (W (.one a1) + W (.one a2)) +
                W (.two a1 a3) * (W (.one a1) + W (.one a3)) + W (.two a2 a3) * (W (.one a2) + W (.one a3)))
      + 4352 * (W (.two a0 a1) * W (.two a0 a1) + W (.two a0 a2) * W (.two a0 a2) + W (.two a0 a3) * W (.two a0 a3) +
                W (.two a1 a2) * W (.two a1 a2) + W (.two a1 a3) * W (.two a1 a3) + W (.two a2 a3) * W (.two a2 a3)) := by
    grind
  dsimp only [inEv] at hB5_sum hB5_eq hOut2 ⊢
  omega

/-! ## Section 5. Perturbation Pointwise & Row-Sum Bounds (`f4AP` and `fErrU u`) -/

private theorem chiEval_eq_zero_of_len_le {inI inJ : Nat → Bool} {f : List Nat → Int} {k : Nat}
    (hf : ∀ S : List Nat, S.length ≤ k → f S = 0) :
    ∀ U : List Nat, U.length ≤ k → chiEval inI inJ f U = 0
  | [], _ => hf [] (Nat.zero_le k)
  | hd :: xs, hlen => by
    dsimp only [chiEval]
    have h1 := chiEval_eq_zero_of_len_le (inI := inI) (inJ := inJ)
      (f := fun S => f (hd :: S)) (k := k - 1)
      (fun S hS => hf (hd :: S) (by simp at hlen ⊢; omega)) xs (by simp at hlen; omega)
    have h2 := chiEval_eq_zero_of_len_le (inI := inI) (inJ := inJ) (f := f) (k := k) hf xs (by simp at hlen; omega)
    rw [h1, h2]; cases inI hd <;> cases inJ hd <;> simp

private theorem chiEval_len3_zero_sub {inI inJ : Nat → Bool} {f : List Nat → Int}
    (hf2 : ∀ S : List Nat, S.length ≤ 2 → f S = 0)
    (u0 u1 u2 : Nat) (hcov : ∀ x ∈ [u0, u1, u2], inI x = true ∨ inJ x = true) :
    chiEval inI inJ f [u0, u1, u2] =
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * f [u0, u1, u2] := by
  have hstep : ∀ x xs (g : List Nat → Int), (inI x = true ∨ inJ x = true) →
      chiEval inI inJ g (x :: xs) = wTake inI inJ x * chiEval inI inJ (fun S => g (x :: S)) xs +
        wSkip inI inJ x * chiEval inI inJ g xs := by
    intro x xs g hx; dsimp only [chiEval, wTake, wSkip]
    cases hi : inI x <;> cases hj : inJ x
    · rw [hi, hj] at hx; rcases hx with h | h <;> cases h
    · simp; omega
    · simp; omega
    · simp
  rw [hstep u0 [u1, u2] f (hcov u0 (by simp)),
      chiEval_eq_zero_of_len_le hf2 [u1, u2] (by simp), Int.mul_zero, Int.add_zero,
      hstep u1 [u2] (fun S => f (u0 :: S)) (hcov u1 (by simp)),
      chiEval_eq_zero_of_len_le (f := fun S => f (u0 :: S)) (k := 1) (fun S hS => hf2 (u0 :: S) (by simp; omega)) [u2] (by simp),
      Int.mul_zero, Int.add_zero,
      hstep u2 [] (fun S => f (u0 :: u1 :: S)) (hcov u2 (by simp)),
      chiEval_eq_zero_of_len_le (f := fun S => f (u0 :: u1 :: S)) (k := 0) (fun S hS => hf2 (u0 :: u1 :: S) (by simp only [List.length_cons]; omega)) [] (by simp),
      Int.mul_zero, Int.add_zero]
  dsimp only [chiEval]; ac_rfl

private theorem chiEval_len4_zero_sub2 {inI inJ : Nat → Bool} {f : List Nat → Int}
    (hf2 : ∀ S : List Nat, S.length ≤ 2 → f S = 0)
    (u0 u1 u2 u3 : Nat) (hcov : ∀ x ∈ [u0, u1, u2, u3], inI x = true ∨ inJ x = true) :
    chiEval inI inJ f [u0, u1, u2, u3] =
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * f [u0, u1, u2, u3]
      + wSkip inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * f [u1, u2, u3]
      + wTake inI inJ u0 * wSkip inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * f [u0, u2, u3]
      + wTake inI inJ u0 * wTake inI inJ u1 * wSkip inI inJ u2 * wTake inI inJ u3 * f [u0, u1, u3]
      + wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wSkip inI inJ u3 * f [u0, u1, u2] := by
  have hstep : ∀ x xs (g : List Nat → Int), (inI x = true ∨ inJ x = true) →
      chiEval inI inJ g (x :: xs) = wTake inI inJ x * chiEval inI inJ (fun S => g (x :: S)) xs +
        wSkip inI inJ x * chiEval inI inJ g xs := by
    intro x xs g hx; dsimp only [chiEval, wTake, wSkip]
    cases hi : inI x <;> cases hj : inJ x
    · rw [hi, hj] at hx; rcases hx with h | h <;> cases h
    · simp; omega
    · simp; omega
    · simp
  rw [hstep u0 [u1, u2, u3] f (hcov u0 (by simp)),
      chiEval_len3_zero_sub hf2 u1 u2 u3 (fun x hx => hcov x (by simp at hx ⊢; grind)),
      hstep u1 [u2, u3] (fun S => f (u0 :: S)) (hcov u1 (by simp)),
      hstep u2 [u3] (fun S => f (u0 :: S)) (hcov u2 (by simp)),
      chiEval_eq_zero_of_len_le (f := fun S => f (u0 :: S)) (k := 1) (fun S hS => hf2 (u0 :: S) (by simp; omega)) [u3] (by simp),
      hstep u3 [] (fun S => f (u0 :: u2 :: S)) (hcov u3 (by simp)),
      chiEval_eq_zero_of_len_le (f := fun S => f (u0 :: u2 :: S)) (k := 0) (fun S hS => hf2 (u0 :: u2 :: S) (by simp only [List.length_cons]; omega)) [] (by simp),
      hstep u2 [u3] (fun S => f (u0 :: u1 :: S)) (hcov u2 (by simp)),
      hstep u3 [] (fun S => f (u0 :: u1 :: S)) (hcov u3 (by simp)),
      chiEval_eq_zero_of_len_le (f := fun S => f (u0 :: u1 :: S)) (k := 0) (fun S hS => hf2 (u0 :: u1 :: S) (by simp only [List.length_cons]; omega)) [] (by simp),
      hstep u3 [] (fun S => f (u0 :: u1 :: u2 :: S)) (hcov u3 (by simp))]
  dsimp only [chiEval]; grind

private theorem fErrU_len_le_2 (u : Nat) (S : List Nat) (hS : S.length ≤ 2) : fErrU u S = 0 := by
  unfold fErrU
  have hlen : (unionSorted S [u]).length ≤ 3 := by
    have h1 : (unionSorted S [u]).length ≤ S.length + 1 := by
      have : ∀ A B : List Nat, (unionSorted A B).length ≤ A.length + B.length := by
        intro A; induction A with
        | nil => intro B; simp [unionSorted]
        | cons x xs ih =>
          intro B
          have hins : ∀ y L, (insSorted y L).length ≤ L.length + 1 := by
            intro y L; induction L with
            | nil => simp [insSorted]
            | cons z zs ihL =>
              dsimp only [insSorted]
              split
              · simp
              · split
                · simp
                · simp only [List.length_cons]; omega
          dsimp only [unionSorted]
          have h1 := ih (insSorted x B)
          have h2 := hins x B
          simp only [List.length_cons]; omega
      have := this S [u]; simp at this; omega
    omega
  rw [has4APList_len_le_3 hlen]; rfl

private theorem f4AP_len_le_3 (S : List Nat) (hS : S.length ≤ 3) : f4AP S = 0 := by
  unfold f4AP; rw [has4APList_len_le_3 hS]; rfl

/-- Exact symmetry `chiEval (I.mem) (J.mem) f (unionRow3 I J) = chiEval (J.mem) (I.mem) f (unionRow3 J I)`. -/
private theorem chiEval_row_symm {N : Nat} (f : List Nat → Int) {I J : Row3} (hI : I.valid N) (hJ : J.valid N) :
    chiEval (fun x => I.mem x) (fun x => J.mem x) f (unionRow3 I J) =
    chiEval (fun x => J.mem x) (fun x => I.mem x) f (unionRow3 J I) := by
  have hU : unionRow3 I J = unionRow3 J I := by
    apply strictlySorted_ext
      (strictlySorted_unionSorted (strictlySorted_row3_toList hJ))
      (strictlySorted_unionSorted (strictlySorted_row3_toList hI))
    intro z; rw [memNat_unionSorted, memNat_unionSorted, Bool.or_comm]
  rw [hU]
  have hsw : ∀ (p q : Nat → Bool) (g : List Nat → Int) (V : List Nat),
      chiEval p q g V = chiEval q p g V := by
    intro p q g V; induction V generalizing g with
    | nil => rfl
    | cons hd xs ih =>
      dsimp only [chiEval]; rw [ih, ih]; cases p hd <;> cases q hd <;> rfl
  exact hsw _ _ _ _

/-- Helper: `has4APList (unionSorted [x, y, z] [u]) = true` implies `is4AP3U x y z u = true` (when `x < y < z` and `u ∉ {x,y,z}`). -/
private theorem is4AP3U_of_has4AP_union3 {x y z u : Nat}
    (hxy : x < y) (hyz : y < z) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (h4 : has4APList (unionSorted [x, y, z] [u]) = true) :
    is4AP3U x y z u = true := by
  have hU : unionSorted [x, y, z] [u] = unionSorted [u] [x, y, z] := by
    apply strictlySorted_ext
      (strictlySorted_unionSorted (by trivial))
      (strictlySorted_unionSorted (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩))
    intro w; rw [memNat_unionSorted, memNat_unionSorted, Bool.or_comm]
  rw [hU, ← is4APTripleWith_eq_has4AP_union hxy hyz hux huy huz] at h4
  unfold is4AP3U
  rw [bne_iff_ne.mpr (by omega : x ≠ y), bne_iff_ne.mpr (by omega : x ≠ z),
      bne_iff_ne.mpr (by omega : y ≠ z), sort3_of_sorted hxy hyz]; simpa using h4

/-- Helper: `has4APList [u0, u1, u2, u3] = true` (`u0 < u1 < u2 < u3`) with `{u0,u1,u2,u3} = {a,b,c,d}` implies `is4AP22U a b c d = true`. -/
private theorem is4AP22U_of_has4AP_4 {a b c d : Nat} {U : List Nat}
    (hab : a ≠ b) (hcd : c ≠ d) (hU : StrictlySorted U) (hlen : U.length = 4)
    (hmem : ∀ z, memNat z U = memNat z [a, b, c, d]) (h4 : has4APList U = true) :
    is4AP22U a b c d = true := by
  obtain ⟨t, s, hs, hUeq⟩ := (is4APList_len4_iff hU hlen).mp h4
  exact is4AP22U_of_4ap hs hab hcd (fun z => by rw [← hmem z, hUeq])

/-- Helper: `absInt (chiEval (.one x) (.two c d) (fErrU u)) ≤ bInt (is4AP22U x u c d = true)` AND `≤ bInt (is4AP3U c d u x = true)`. -/
private theorem abs_chi_fErrU_12 {x c d u : Nat} (hcd : c < d) :
    absInt (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU u) (unionRow3 (.one x) (.two c d))) ≤
      bInt (is4AP22U x u c d = true) ∧
    absInt (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU u) (unionRow3 (.one x) (.two c d))) ≤
      bInt (is4AP3U c d u x = true) := by
  have hU_ss : StrictlySorted (unionRow3 (.one x) (.two c d)) :=
    strictlySorted_unionSorted (show StrictlySorted [c, d] from ⟨hcd, trivial⟩)
  by_cases hxin : x = c ∨ x = d
  · have hlen2 : (unionRow3 (.one x) (.two c d)).length ≤ 2 := by
      rcases hxin with rfl | rfl
      · have : unionRow3 (.one x) (.two x d) = [x, d] := by
          apply strictlySorted_ext hU_ss (show StrictlySorted [x, d] from ⟨hcd, trivial⟩)
          intro w; unfold unionRow3; rw [memNat_unionSorted]; simp only [Row3.toList, memNat, Bool.or_false]; cases w == x <;> cases w == d <;> rfl
        rw [this]; simp
      · have : unionRow3 (.one x) (.two c x) = [c, x] := by
          apply strictlySorted_ext hU_ss (show StrictlySorted [c, x] from ⟨hcd, trivial⟩)
          intro w; unfold unionRow3; rw [memNat_unionSorted]; simp only [Row3.toList, memNat, Bool.or_false]; cases w == c <;> cases w == x <;> rfl
        rw [this]; simp
    rw [chiEval_eq_zero_of_len_le (fErrU_len_le_2 u) _ hlen2, absInt_zero]
    exact ⟨bInt_nonneg _, bInt_nonneg _⟩
  · have hxc : x ≠ c := fun h => hxin (Or.inl h)
    have hxd : x ≠ d := fun h => hxin (Or.inr h)
    have hs3 := sort3_strict hxc hxd (by omega : c ≠ d)
    match hst : sort3 x c d with
    | (u0, u1, u2) =>
      rw [hst] at hs3
      have hUeq : unionRow3 (.one x) (.two c d) = [u0, u1, u2] := by
        apply strictlySorted_ext hU_ss (show StrictlySorted [u0, u1, u2] from ⟨hs3.1, hs3.2.1, trivial⟩)
        intro w; unfold unionRow3; rw [memNat_unionSorted, hs3.2.2 w]
        simp only [Row3.toList, memNat, Bool.or_false]
      rw [hUeq]
      have hcov : ∀ w ∈ [u0, u1, u2], (Row3.one x).mem w = true ∨ (Row3.two c d).mem w = true := by
        intro w hw
        have hm : memNat w [u0, u1, u2] = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> simp [memNat]
        rw [hs3.2.2 w] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with rfl | rfl | rfl
        · left; simp [Row3.mem]
        · right; simp [Row3.mem]
        · right; simp [Row3.mem]
      rw [chiEval_len3_zero_sub (fErrU_len_le_2 u) u0 u1 u2 hcov]
      have hwt : ∀ w, (Row3.one x).mem w = true → (Row3.two c d).mem w = true → False := by
        intro w h1 h2; simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
      have hT : ∀ w, wTake (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) w = 1 := by
        intro w; unfold wTake; dsimp only
        by_cases h1 : (Row3.one x).mem w = true <;> by_cases h2 : (Row3.two c d).mem w = true
        · exact False.elim (hwt w h1 h2)
        · simp [Bool.eq_false_iff.mpr h2]
        · simp [Bool.eq_false_iff.mpr h1]
        · simp [Bool.eq_false_iff.mpr h1]
      rw [hT u0, hT u1, hT u2, Int.one_mul, Int.one_mul, Int.one_mul]
      unfold fErrU
      by_cases huin : memNat u [u0, u1, u2] = true
      · have hlen3 : (unionSorted [u0, u1, u2] [u]).length ≤ 3 := by
          have hl := length_unionSorted_singleton [u0, u1, u2] (show StrictlySorted [u0, u1, u2] from ⟨hs3.1, hs3.2.1, trivial⟩) u
          simp only [huin, ↓reduceIte, List.length_cons, List.length_nil] at hl; omega
        simp only [has4APList_len_le_3 hlen3, Bool.false_eq_true, ↓reduceIte, absInt_zero]
        exact ⟨bInt_nonneg _, bInt_nonneg _⟩
      · have huf : memNat u [u0, u1, u2] = false := Bool.eq_false_iff.mpr huin
        have hu_ne : u ≠ u0 ∧ u ≠ u1 ∧ u ≠ u2 := by
          simp only [memNat, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huf
          exact ⟨huf.1, huf.2.1, huf.2.2⟩
        have hux : u ≠ x := by
          intro h; subst h
          have : memNat u [u0, u1, u2] = true := by rw [hs3.2.2 u]; simp [memNat]
          rw [this] at huf; cases huf
        have huc : u ≠ c := by
          intro h; subst h
          have : memNat u [u0, u1, u2] = true := by rw [hs3.2.2 u]; simp [memNat]
          rw [this] at huf; cases huf
        have hud : u ≠ d := by
          intro h; subst h
          have : memNat u [u0, u1, u2] = true := by rw [hs3.2.2 u]; simp [memNat]
          rw [this] at huf; cases huf
        cases h4 : has4APList (unionSorted [u0, u1, u2] [u]) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, absInt_zero]; exact ⟨bInt_nonneg _, bInt_nonneg _⟩
        | true =>
          simp only [huf, Bool.false_eq_true, ↓reduceIte]
          have h4_ss : StrictlySorted (unionSorted [u0, u1, u2] [u]) :=
            strictlySorted_unionSorted (by trivial)
          have h4_len : (unionSorted [u0, u1, u2] [u]).length = 4 := by
            have hl := length_unionSorted_singleton [u0, u1, u2] (show StrictlySorted [u0, u1, u2] from ⟨hs3.1, hs3.2.1, trivial⟩) u
            simp only [huf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hl; exact hl
          have h4_mem : ∀ z, memNat z (unionSorted [u0, u1, u2] [u]) = memNat z [x, u, c, d] := by
            intro z; rw [memNat_unionSorted, hs3.2.2 z]
            simp only [memNat, Bool.or_false]; cases z == x <;> cases z == c <;> cases z == d <;> cases z == u <;> rfl
          have h22 : is4AP22U x u c d = true := is4AP22U_of_has4AP_4 (Ne.symm hux) (by omega) h4_ss h4_len h4_mem h4
          have h3u : is4AP3U c d u x = true := by
            obtain ⟨t, s, hs_p, hUe⟩ := (is4APList_len4_iff h4_ss h4_len).mp h4
            exact is4AP3U_of_4ap hs_p (by omega) (Ne.symm huc) (Ne.symm hud) hxc hxd (Ne.symm hux)
              (fun z => by rw [← hUe, h4_mem z]; simp only [memNat, Bool.or_false]; cases z == x <;> cases z == c <;> cases z == d <;> cases z == u <;> rfl)
          rw [bInt_pos h22, bInt_pos h3u]; decide

/-- Pointwise bound on `absInt (chiEval (.two a b) (.two c d) f4AP)` (`≤ bInt (is4AP22U a b c d = true)`). -/
private theorem abs_chi_f4AP_22 {a b c d : Nat} (hab : a < b) (hcd : c < d) :
    absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))) ≤
      bInt (is4AP22U a b c d = true) := by
  have hU_ss : StrictlySorted (unionRow3 (.two a b) (.two c d)) :=
    strictlySorted_unionSorted (show StrictlySorted [c, d] from ⟨hcd, trivial⟩)
  by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  · obtain ⟨hac, had, hbc, hbd⟩ := hdisj
    have hlen4 : (unionRow3 (.two a b) (.two c d)).length = 4 := by
      have h1 := length_unionSorted_add_inter [a, b] [c, d] ⟨hab, trivial⟩ ⟨hcd, trivial⟩
      have hcb : countBoth (fun x => memNat x [a, b]) (fun x => memNat x [c, d]) (unionSorted [a, b] [c, d]) = 0 := by
        have haux : ∀ V : List Nat, countBoth (fun x => memNat x [a, b]) (fun x => memNat x [c, d]) V = 0 := by
          intro V; induction V with
          | nil => rfl
          | cons y ys ih =>
            dsimp only [countBoth]; rw [ih]
            by_cases h1 : y = a ∨ y = b
            · have h2 : memNat y [c, d] = false := by
                rcases h1 with rfl | rfl <;> simp [memNat, beq_false_of_ne hac, beq_false_of_ne had, beq_false_of_ne hbc, beq_false_of_ne hbd]
              simp [h2]
            · have h2 : memNat y [a, b] = false := by
                simp [memNat, beq_false_of_ne (fun h => h1 (Or.inl h)), beq_false_of_ne (fun h => h1 (Or.inr h))]
              simp [h2]
        exact haux _
      unfold unionRow3 Row3.toList; rw [hcb] at h1; simp at h1; omega
    match hUeq : unionRow3 (.two a b) (.two c d) with
    | [u0, u1, u2, u3] =>
      rw [hUeq] at hU_ss
      have hcov : ∀ x ∈ [u0, u1, u2, u3], (Row3.two a b).mem x = true ∨ (Row3.two c d).mem x = true := by
        intro x hx
        have hm : memNat x [u0, u1, u2, u3] = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [memNat]
        rw [← hUeq] at hm; unfold unionRow3 at hm
        rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hm; exact hm
      rw [chiEval_len4_zero_sub2 (fun S hS => f4AP_len_le_3 S (by omega)) u0 u1 u2 u3 hcov,
          f4AP_len_le_3 [u1, u2, u3] (by simp), f4AP_len_le_3 [u0, u2, u3] (by simp),
          f4AP_len_le_3 [u0, u1, u3] (by simp), f4AP_len_le_3 [u0, u1, u2] (by simp)]
      have hT : ∀ w, wTake (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) w = 1 := by
        intro w; unfold wTake; dsimp only
        by_cases h1 : (Row3.two a b).mem w = true <;> by_cases h2 : (Row3.two c d).mem w = true
        · simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
        · simp [Bool.eq_false_iff.mpr h2]
        · simp [Bool.eq_false_iff.mpr h1]
        · simp [Bool.eq_false_iff.mpr h1]
      rw [hT u0, hT u1, hT u2, hT u3]
      simp only [Int.mul_zero, Int.add_zero, Int.one_mul]
      unfold f4AP
      cases h4 : has4APList [u0, u1, u2, u3] with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, absInt_zero]; exact bInt_nonneg _
      | true =>
        simp only [↓reduceIte]
        have hmem : ∀ z, memNat z [u0, u1, u2, u3] = memNat z [a, b, c, d] := by
          intro z; rw [← hUeq]; unfold unionRow3; rw [memNat_unionSorted]
          simp only [Row3.toList, memNat, Bool.or_false, Bool.or_assoc]
        rw [bInt_pos (is4AP22U_of_has4AP_4 (by omega) (by omega) hU_ss rfl hmem h4)]; decide
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hUeq] at hlen4; simp at hlen4
  · -- Overlapping pairs: `|I ∪ J| ≤ 3` → `chiEval = 0`!
    have hlen3 : (unionRow3 (.two a b) (.two c d)).length ≤ 3 := by
      have h1 := length_unionSorted_add_inter [a, b] [c, d] ⟨hab, trivial⟩ ⟨hcd, trivial⟩
      have hcb_pos : 1 ≤ countBoth (fun x => memNat x [a, b]) (fun x => memNat x [c, d]) (unionSorted [a, b] [c, d]) := by
        have hmem_both : ∃ w, memNat w [a, b] = true ∧ memNat w [c, d] = true := by
          by_cases e1 : a = c; · exact ⟨a, by simp [memNat], by rw [e1]; simp [memNat]⟩
          by_cases e2 : a = d; · exact ⟨a, by simp [memNat], by rw [e2]; simp [memNat]⟩
          by_cases e3 : b = c; · exact ⟨b, by simp [memNat], by rw [e3]; simp [memNat]⟩
          have e4 : b = d := by omega
          exact ⟨b, by simp [memNat], by rw [e4]; simp [memNat]⟩
        obtain ⟨w, hwa, hwc⟩ := hmem_both
        have hwU : memNat w (unionSorted [a, b] [c, d]) = true := by rw [memNat_unionSorted, hwa]; rfl
        have haux : ∀ V : List Nat, memNat w V = true →
            1 ≤ countBoth (fun x => memNat x [a, b]) (fun x => memNat x [c, d]) V := by
          intro V; induction V with
          | nil => intro hm; simp [memNat] at hm
          | cons y ys ih =>
            intro hm; dsimp only [countBoth]
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hm
            rcases hm with rfl | hys
            · simp only [hwa, hwc, Bool.and_self, ↓reduceIte]; omega
            · have := ih hys; split <;> omega
        exact haux _ hwU
      change (unionSorted [a, b] [c, d]).length ≤ 3; simp at h1; omega
    rw [chiEval_eq_zero_of_len_le f4AP_len_le_3 _ hlen3, absInt_zero]; exact bInt_nonneg _

/-- Pointwise bound on `absInt (chiEval (.two a b) (.two c d) (fErrU u))`! -/
private theorem abs_chi_fErrU_22 {a b c d u : Nat} (hab : a < b) (hcd : c < d) :
    absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU u) (unionRow3 (.two a b) (.two c d))) ≤
      15 * ((if c = a then bInt (is4AP3U a b u d = true) else 0) +
            (if d = a then bInt (is4AP3U a b u c = true) else 0) +
            (if c = b then bInt (is4AP3U a b u d = true) else 0) +
            (if d = b then bInt (is4AP3U a b u c = true) else 0)) +
      16 * bInt (is4AP22U a b c d = true) +
      3 * bInt (is4AP22U a u c d = true) +
      3 * bInt (is4AP22U b u c d = true) +
      3 * (bInt (is4AP3U a b u c = true) * bInt (is4AP3U a b u d = true)) := by
  have hU_ss : StrictlySorted (unionRow3 (.two a b) (.two c d)) :=
    strictlySorted_unionSorted (show StrictlySorted [c, d] from ⟨hcd, trivial⟩)
  have hov_nn : 0 ≤ 15 * ((if c = a then bInt (is4AP3U a b u d = true) else 0) +
                (if d = a then bInt (is4AP3U a b u c = true) else 0) +
                (if c = b then bInt (is4AP3U a b u d = true) else 0) +
                (if d = b then bInt (is4AP3U a b u c = true) else 0)) :=
    Int.mul_nonneg (by decide)
      (Int.add_nonneg
        (Int.add_nonneg
          (Int.add_nonneg
            (by split; exact bInt_nonneg _; exact Int.le_refl 0)
            (by split; exact bInt_nonneg _; exact Int.le_refl 0))
          (by split; exact bInt_nonneg _; exact Int.le_refl 0))
        (by split; exact bInt_nonneg _; exact Int.le_refl 0))
  have hnn_rhs : ∀ x : Int, x = 0 →
      x ≤ 15 * ((if c = a then bInt (is4AP3U a b u d = true) else 0) +
                (if d = a then bInt (is4AP3U a b u c = true) else 0) +
                (if c = b then bInt (is4AP3U a b u d = true) else 0) +
                (if d = b then bInt (is4AP3U a b u c = true) else 0)) +
          16 * bInt (is4AP22U a b c d = true) + 3 * bInt (is4AP22U a u c d = true) +
          3 * bInt (is4AP22U b u c d = true) + 3 * (bInt (is4AP3U a b u c = true) * bInt (is4AP3U a b u d = true)) := by
    intro x hx; rw [hx]
    have b1 := bInt_nonneg (is4AP3U a b u d = true); have b2 := bInt_nonneg (is4AP3U a b u c = true)
    have b3 := bInt_nonneg (is4AP22U a b c d = true); have b4 := bInt_nonneg (is4AP22U a u c d = true)
    have b5 := bInt_nonneg (is4AP22U b u c d = true); have b6 := Int.mul_nonneg b2 b1
    omega
  by_cases heq : a = c ∧ b = d
  · rcases heq with ⟨rfl, rfl⟩
    have hU2 : unionRow3 (.two a b) (.two a b) = [a, b] := by
      apply strictlySorted_ext hU_ss (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
      intro z; unfold unionRow3; rw [memNat_unionSorted]; simp [Row3.toList, memNat]
    rw [hU2, chiEval_eq_zero_of_len_le (fErrU_len_le_2 u) [a, b] (by simp), absInt_zero]
    exact hnn_rhs 0 rfl
  · by_cases hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
    · -- Case A: Disjoint pairs (`|U| = 4`, every `wTake = 1, wSkip = -1`)!
      obtain ⟨hac, had, hbc, hbd⟩ := hdisj
      have hlen4 : (unionRow3 (.two a b) (.two c d)).length = 4 := by
        have h1 := length_unionSorted_add_inter [a, b] [c, d] ⟨hab, trivial⟩ ⟨hcd, trivial⟩
        have hcb : countBoth (fun x => memNat x [a, b]) (fun x => memNat x [c, d]) (unionSorted [a, b] [c, d]) = 0 := by
          have haux : ∀ V : List Nat, countBoth (fun x => memNat x [a, b]) (fun x => memNat x [c, d]) V = 0 := by
            intro V; induction V with
            | nil => rfl
            | cons y ys ih =>
              dsimp only [countBoth]; rw [ih]
              by_cases h1 : y = a ∨ y = b
              · have h2 : memNat y [c, d] = false := by
                  rcases h1 with rfl | rfl <;> simp [memNat, beq_false_of_ne hac, beq_false_of_ne had, beq_false_of_ne hbc, beq_false_of_ne hbd]
                simp [h2]
              · have h2 : memNat y [a, b] = false := by
                  simp [memNat, beq_false_of_ne (fun h => h1 (Or.inl h)), beq_false_of_ne (fun h => h1 (Or.inr h))]
                simp [h2]
          exact haux _
        unfold unionRow3 Row3.toList; rw [hcb] at h1; simp at h1; omega
      match hUeq : unionRow3 (.two a b) (.two c d) with
      | [u0, u1, u2, u3] =>
        rw [hUeq] at hU_ss
        have hmem_U : ∀ z, memNat z [u0, u1, u2, u3] = memNat z [a, b, c, d] := by
          intro z; rw [← hUeq]; unfold unionRow3; rw [memNat_unionSorted]
          simp only [Row3.toList, memNat, Bool.or_false, Bool.or_assoc]
        have hcov : ∀ x ∈ [u0, u1, u2, u3], (Row3.two a b).mem x = true ∨ (Row3.two c d).mem x = true := by
          intro x hx
          have hm : memNat x [u0, u1, u2, u3] = true := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp [memNat]
          rw [← hUeq] at hm; unfold unionRow3 at hm
          rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hm; exact hm
        rw [chiEval_len4_zero_sub2 (fErrU_len_le_2 u) u0 u1 u2 u3 hcov]
        have hT : ∀ w, wTake (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) w = 1 := by
          intro w; unfold wTake; dsimp only
          by_cases h1 : (Row3.two a b).mem w = true <;> by_cases h2 : (Row3.two c d).mem w = true
          · simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
          · simp [Bool.eq_false_iff.mpr h2]
          · simp [Bool.eq_false_iff.mpr h1]
          · simp [Bool.eq_false_iff.mpr h1]
        have hS : ∀ w, wSkip (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) w = -1 := by
          intro w; unfold wSkip; dsimp only
          by_cases h1 : (Row3.two a b).mem w = true <;> by_cases h2 : (Row3.two c d).mem w = true
          · simp only [Row3.mem, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
          · simp [Bool.eq_false_iff.mpr h2]
          · simp [Bool.eq_false_iff.mpr h1]
          · simp [Bool.eq_false_iff.mpr h1]
        rw [hT u0, hT u1, hT u2, hT u3, hS u0, hS u1, hS u2, hS u3]
        have hexp :
            1 * 1 * 1 * 1 * fErrU u [u0, u1, u2, u3] + -1 * 1 * 1 * 1 * fErrU u [u1, u2, u3] +
            1 * -1 * 1 * 1 * fErrU u [u0, u2, u3] + 1 * 1 * -1 * 1 * fErrU u [u0, u1, u3] +
            1 * 1 * 1 * -1 * fErrU u [u0, u1, u2] =
            fErrU u [u0, u1, u2, u3] - fErrU u [u1, u2, u3] - fErrU u [u0, u2, u3] -
            fErrU u [u0, u1, u3] - fErrU u [u0, u1, u2] := by grind
        rw [hexp]
        have h01 : u0 < u1 := hU_ss.1
        have h12 : u1 < u2 := hU_ss.2.1
        have h23 : u2 < u3 := hU_ss.2.2.1
        by_cases huin : memNat u [u0, u1, u2, u3] = true
        · -- Subcase A1: `u ∈ U` → `chiEval = 16 * [has4AP U]`!
          have hU_u : unionSorted [u0, u1, u2, u3] [u] = [u0, u1, u2, u3] := by
            apply strictlySorted_ext (strictlySorted_unionSorted (by trivial)) hU_ss
            intro z; rw [memNat_unionSorted]
            by_cases hzu : z = u
            · subst hzu; rw [show memNat z [z] = true by simp [memNat], Bool.or_true, huin]
            · simp [memNat, beq_false_of_ne hzu]
          have hsub_u : ∀ x0 x1 x2 : Nat, x0 < x1 → x1 < x2 →
              memNat u [x0, x1, x2] = true → fErrU u [x0, x1, x2] = 0 := by
            intro x0 x1 x2 hx01 hx12 hmu; unfold fErrU
            have hl : (unionSorted [x0, x1, x2] [u]).length ≤ 3 := by
              have hlen := length_unionSorted_singleton [x0, x1, x2] (show StrictlySorted [x0, x1, x2] from ⟨hx01, hx12, trivial⟩) u
              simp only [hmu, ↓reduceIte, List.length_cons, List.length_nil] at hlen; omega
            rw [has4APList_len_le_3 hl]; rfl
          have hsub_miss : ∀ (L : List Nat), StrictlySorted L →
              (∀ z, memNat z (unionSorted L [u]) = memNat z [u0, u1, u2, u3]) →
              memNat u L = false → fErrU u L = f4AP [u0, u1, u2, u3] := by
            intro L _ hm hmf; unfold fErrU f4AP
            have heqL : unionSorted L [u] = [u0, u1, u2, u3] :=
              strictlySorted_ext (strictlySorted_unionSorted (by trivial)) hU_ss hm
            simp only [heqL, hmf, Bool.false_eq_true, ↓reduceIte]
          have hval : fErrU u [u0, u1, u2, u3] - fErrU u [u1, u2, u3] - fErrU u [u0, u2, u3] -
              fErrU u [u0, u1, u3] - fErrU u [u0, u1, u2] = 16 * f4AP [u0, u1, u2, u3] := by
            have hfull : fErrU u [u0, u1, u2, u3] = 17 * f4AP [u0, u1, u2, u3] := by
              unfold fErrU f4AP; simp only [hU_u, huin, ↓reduceIte]; split <;> decide
            rw [hfull]
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at huin
            rcases huin with rfl | rfl | rfl | rfl
            · rw [hsub_miss [u1, u2, u3] ⟨h12, h23, trivial⟩
                    (fun z => by rw [memNat_unionSorted]; simp [memNat]; cases z == u <;> cases z == u1 <;> cases z == u2 <;> cases z == u3 <;> rfl)
                    (by simp [memNat, beq_false_of_ne (by omega : u ≠ u1), beq_false_of_ne (by omega : u ≠ u2), beq_false_of_ne (by omega : u ≠ u3)]),
                  hsub_u u u2 u3 (by omega) h23 (by simp [memNat]),
                  hsub_u u u1 u3 h01 (by omega) (by simp [memNat]),
                  hsub_u u u1 u2 h01 h12 (by simp [memNat])]; omega
            · rw [hsub_u u u2 u3 h12 h23 (by simp [memNat]),
                  hsub_miss [u0, u2, u3] ⟨by omega, h23, trivial⟩
                    (fun z => by rw [memNat_unionSorted]; simp [memNat]; cases z == u0 <;> cases z == u <;> cases z == u2 <;> cases z == u3 <;> rfl)
                    (by simp [memNat, beq_false_of_ne (by omega : u ≠ u0), beq_false_of_ne (by omega : u ≠ u2), beq_false_of_ne (by omega : u ≠ u3)]),
                  hsub_u u0 u u3 h01 (by omega) (by simp [memNat]),
                  hsub_u u0 u u2 h01 h12 (by simp [memNat])]; omega
            · rw [hsub_u u1 u u3 h12 h23 (by simp [memNat]),
                  hsub_u u0 u u3 (by omega) h23 (by simp [memNat]),
                  hsub_miss [u0, u1, u3] ⟨h01, by omega, trivial⟩
                    (fun z => by rw [memNat_unionSorted]; simp [memNat]; cases z == u0 <;> cases z == u1 <;> cases z == u <;> cases z == u3 <;> rfl)
                    (by simp [memNat, beq_false_of_ne (by omega : u ≠ u0), beq_false_of_ne (by omega : u ≠ u1), beq_false_of_ne (by omega : u ≠ u3)]),
                  hsub_u u0 u1 u h01 h12 (by simp [memNat])]; omega
            · rw [hsub_u u1 u2 u h12 h23 (by simp [memNat]),
                  hsub_u u0 u2 u (by omega) h23 (by simp [memNat]),
                  hsub_u u0 u1 u h01 (by omega) (by simp [memNat]),
                  hsub_miss [u0, u1, u2] ⟨h01, h12, trivial⟩
                    (fun z => by rw [memNat_unionSorted]; simp [memNat]; cases z == u0 <;> cases z == u1 <;> cases z == u2 <;> cases z == u <;> rfl)
                    (by simp [memNat, beq_false_of_ne (by omega : u ≠ u0), beq_false_of_ne (by omega : u ≠ u1), beq_false_of_ne (by omega : u ≠ u2)])]; omega
          rw [hval]; unfold f4AP
          cases h4 : has4APList [u0, u1, u2, u3] with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, absInt_zero]; exact hnn_rhs 0 rfl
          | true =>
            simp only [↓reduceIte, Int.mul_one, absInt_of_nonneg (by decide : (0 : Int) ≤ 16)]
            have h22 := is4AP22U_of_has4AP_4 (by omega) (by omega) hU_ss rfl hmem_U h4
            rw [bInt_pos h22]
            have b1 := bInt_nonneg (is4AP3U a b u d = true); have b2 := bInt_nonneg (is4AP3U a b u c = true)
            have b4 := bInt_nonneg (is4AP22U a u c d = true); have b5 := bInt_nonneg (is4AP22U b u c d = true)
            have b6 := Int.mul_nonneg b2 b1
            omega
        · -- Subcase A2: `u ∉ U` (`|U ∪ {u}| = 5`): nonzero ONLY if `4AP(U)` OR ≥2 of the four 3-subsets form a 4-AP with `u`!
          have huf : memNat u [u0, u1, u2, u3] = false := Bool.eq_false_iff.mpr huin
          have hu_ne : u ≠ u0 ∧ u ≠ u1 ∧ u ≠ u2 ∧ u ≠ u3 := by
            simp only [memNat, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huf
            exact ⟨huf.1, huf.2.1, huf.2.2.1, huf.2.2.2⟩
          have hu_abcd : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by
            have hma := (hmem_U u).symm; rw [huf] at hma
            simp only [memNat, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hma
            exact ⟨hma.1, hma.2.1, hma.2.2.1, hma.2.2.2⟩
          have hf_out : ∀ (L : List Nat), (∀ z, memNat z L = true → memNat z [u0, u1, u2, u3] = true) →
              fErrU u L = bInt (has4APList (unionSorted L [u]) = true) := by
            intro L hL; unfold fErrU bInt
            have hnu : memNat u L = false := by
              cases h : memNat u L with
              | false => rfl
              | true => have := hL u h; rw [huf] at this; cases this
            simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          rw [hf_out [u0, u1, u2, u3] (fun _ h => h),
              hf_out [u1, u2, u3] (fun z h => by simp [memNat] at h ⊢; grind),
              hf_out [u0, u2, u3] (fun z h => by simp [memNat] at h ⊢; grind),
              hf_out [u0, u1, u3] (fun z h => by simp [memNat] at h ⊢; grind),
              hf_out [u0, u1, u2] (fun z h => by simp [memNat] at h ⊢; grind)]
          -- Relate `has4APList (unionSorted [u0,u1,u2,u3] [u])` to `has4APList [u0,u1,u2,u3]` OR one of the 4 subsets!
          have h5_iff : has4APList (unionSorted [u0, u1, u2, u3] [u]) = true ↔
              has4APList [u0, u1, u2, u3] = true ∨
              has4APList (unionSorted [u1, u2, u3] [u]) = true ∨
              has4APList (unionSorted [u0, u2, u3] [u]) = true ∨
              has4APList (unionSorted [u0, u1, u3] [u]) = true ∨
              has4APList (unionSorted [u0, u1, u2] [u]) = true := by
            constructor
            · intro h5
              obtain ⟨t, s, hs, m0, m1, m2, m3⟩ := (has4APList_iff _).mp h5
              have hm : ∀ w, memNat w (unionSorted [u0, u1, u2, u3] [u]) = true →
                  w = u0 ∨ w = u1 ∨ w = u2 ∨ w = u3 ∨ w = u := by
                intro w hw; rw [memNat_unionSorted] at hw
                simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hw; grind
              have hmiss : ∃ r ∈ [u0, u1, u2, u3, u],
                  r ≠ t ∧ r ≠ t + s ∧ r ≠ t + 2 * s ∧ r ≠ t + 3 * s :=
                Classical.byContradiction fun hall => by
                  have ha : ∀ r ∈ [u0, u1, u2, u3, u], r = t ∨ r = t + s ∨ r = t + 2 * s ∨ r = t + 3 * s := fun r hr =>
                    Classical.byContradiction fun hnr => hall ⟨r, hr, by grind⟩
                  have r0 := ha u0 (by simp); have r1 := ha u1 (by simp); have r2 := ha u2 (by simp)
                  have r3 := ha u3 (by simp); have r4 := ha u (by simp)
                  omega
              rcases hmiss with ⟨r, hr, hrt0, hrt1, hrt2, hrt3⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              have hput : ∀ (L : List Nat),
                  (∀ w, w = u0 ∨ w = u1 ∨ w = u2 ∨ w = u3 ∨ w = u → w ≠ r → memNat w L = true) →
                  has4APList L = true := by
                intro L hL; rw [has4APList_iff]
                exact ⟨t, s, hs, hL _ (hm _ m0) (Ne.symm hrt0), hL _ (hm _ m1) (Ne.symm hrt1),
                       hL _ (hm _ m2) (Ne.symm hrt2), hL _ (hm _ m3) (Ne.symm hrt3)⟩
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · right; left; exact hput _ (fun w hw hne => by rw [memNat_unionSorted]; simp [memNat]; grind)
              · right; right; left; exact hput _ (fun w hw hne => by rw [memNat_unionSorted]; simp [memNat]; grind)
              · right; right; right; left; exact hput _ (fun w hw hne => by rw [memNat_unionSorted]; simp [memNat]; grind)
              · right; right; right; right; exact hput _ (fun w hw hne => by rw [memNat_unionSorted]; simp [memNat]; grind)
              · left; exact hput _ (fun w hw hne => by simp [memNat]; grind)
            · intro hor
              have hmono : ∀ L : List Nat, (∀ z, memNat z L = true → memNat z (unionSorted [u0, u1, u2, u3] [u]) = true) →
                  has4APList L = true → has4APList (unionSorted [u0, u1, u2, u3] [u]) = true := by
                intro L hL h4L; obtain ⟨t, s, hs, m0, m1, m2, m3⟩ := (has4APList_iff _).mp h4L
                exact (has4APList_iff _).mpr ⟨t, s, hs, hL _ m0, hL _ m1, hL _ m2, hL _ m3⟩
              rcases hor with h | h | h | h | h
              · exact hmono _ (fun z hz => by rw [memNat_unionSorted, hz]; rfl) h
              · exact hmono _ (fun z hz => by rw [memNat_unionSorted] at hz ⊢; simp [memNat] at hz ⊢; grind) h
              · exact hmono _ (fun z hz => by rw [memNat_unionSorted] at hz ⊢; simp [memNat] at hz ⊢; grind) h
              · exact hmono _ (fun z hz => by rw [memNat_unionSorted] at hz ⊢; simp [memNat] at hz ⊢; grind) h
              · exact hmono _ (fun z hz => by rw [memNat_unionSorted] at hz ⊢; simp [memNat] at hz ⊢; grind) h
          -- Case split on `has4APList [u0, u1, u2, u3]`!
          by_cases hU4 : has4APList [u0, u1, u2, u3] = true
          · have h22 := is4AP22U_of_has4AP_4 (by omega) (by omega) hU_ss rfl hmem_U hU4
            rw [bInt_pos h22]
            have hle4 : absInt (bInt (has4APList (unionSorted [u0, u1, u2, u3] [u]) = true) -
                bInt (has4APList (unionSorted [u1, u2, u3] [u]) = true) -
                bInt (has4APList (unionSorted [u0, u2, u3] [u]) = true) -
                bInt (has4APList (unionSorted [u0, u1, u3] [u]) = true) -
                bInt (has4APList (unionSorted [u0, u1, u2] [u]) = true)) ≤ 4 := by
              unfold bInt absInt; split <;> split <;> split <;> split <;> split <;> split <;> omega
            have b1 := bInt_nonneg (is4AP3U a b u d = true); have b2 := bInt_nonneg (is4AP3U a b u c = true)
            have b4 := bInt_nonneg (is4AP22U a u c d = true); have b5 := bInt_nonneg (is4AP22U b u c d = true)
            have b6 := Int.mul_nonneg b2 b1
            omega
          · -- `has4APList U = false`: then nonzero implies AT LEAST TWO of the 4 subsets form a 4-AP with `u`!
            -- Even simpler: pick ANY 2 of the 4 subsets `[u1,u2,u3], [u0,u2,u3], [u0,u1,u3], [u0,u1,u2]`!
            -- Notice the 4 subsets correspond to dropping `a`, dropping `b`, dropping `c`, dropping `d`!
            have hdrop_map : ∀ (x : Nat), memNat x [a, b, c, d] = true →
                ∀ (L : List Nat), StrictlySorted L → L.length = 3 →
                  (∀ z, memNat z L = (memNat z [a, b, c, d] && (z != x))) →
                  has4APList (unionSorted L [u]) = true →
                  (x = a → is4AP22U b u c d = true) ∧
                  (x = b → is4AP22U a u c d = true) ∧
                  (x = c → is4AP3U a b u d = true) ∧
                  (x = d → is4AP3U a b u c = true) := by
              intro x _ L hLss hLlen hLmem h4L
              have hLu_ss : StrictlySorted (unionSorted L [u]) := strictlySorted_unionSorted (by trivial)
              have hnuL : memNat u L = false := by
                rw [hLmem u]; simp [memNat, beq_false_of_ne hu_abcd.1, beq_false_of_ne hu_abcd.2.1,
                                    beq_false_of_ne hu_abcd.2.2.1, beq_false_of_ne hu_abcd.2.2.2]
              have hLu_len : (unionSorted L [u]).length = 4 := by
                have hl := length_unionSorted_singleton L hLss u
                simp only [hnuL, Bool.false_eq_true, ↓reduceIte, hLlen] at hl; exact hl
              obtain ⟨t, s, hs_p, hUe⟩ := (is4APList_len4_iff hLu_ss hLu_len).mp h4L
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro hxa; subst x
                refine is4AP22U_of_4ap (t := t) hs_p (Ne.symm hu_abcd.2.1) (by omega) (fun z => ?_)
                rw [← hUe, memNat_unionSorted, hLmem z]
                simp only [memNat, Bool.or_false]
                by_cases z_a : z = a
                · subst z; simp [beq_false_of_ne (by omega : a ≠ b), beq_false_of_ne hu_abcd.1.symm, beq_false_of_ne hac, beq_false_of_ne had]
                · simp [beq_false_of_ne z_a, bne_iff_ne.mpr z_a]; cases z == b <;> cases z == c <;> cases z == d <;> cases z == u <;> rfl
              · intro hxb; subst x
                refine is4AP22U_of_4ap (t := t) hs_p (Ne.symm hu_abcd.1) (by omega) (fun z => ?_)
                rw [← hUe, memNat_unionSorted, hLmem z]
                simp only [memNat, Bool.or_false]
                by_cases z_b : z = b
                · subst z; simp [beq_false_of_ne (by omega : b ≠ a), beq_false_of_ne hu_abcd.2.1.symm, beq_false_of_ne hbc, beq_false_of_ne hbd]
                · simp [beq_false_of_ne z_b, bne_iff_ne.mpr z_b]; cases z == a <;> cases z == c <;> cases z == d <;> cases z == u <;> rfl
              · intro hxc; subst x
                refine is4AP3U_of_4ap (t := t) hs_p (by omega) (Ne.symm hu_abcd.1) (Ne.symm hu_abcd.2.1) (Ne.symm had) (Ne.symm hbd) (Ne.symm hu_abcd.2.2.2) (fun z => ?_)
                rw [← hUe, memNat_unionSorted, hLmem z]
                simp only [memNat, Bool.or_false]
                by_cases z_c : z = c
                · subst z; simp [beq_false_of_ne hac.symm, beq_false_of_ne hbc.symm, beq_false_of_ne hu_abcd.2.2.1.symm, beq_false_of_ne (by omega : c ≠ d)]
                · simp [beq_false_of_ne z_c, bne_iff_ne.mpr z_c]; cases z == a <;> cases z == b <;> cases z == d <;> cases z == u <;> rfl
              · intro hxd; subst x
                refine is4AP3U_of_4ap (t := t) hs_p (by omega) (Ne.symm hu_abcd.1) (Ne.symm hu_abcd.2.1) (Ne.symm hac) (Ne.symm hbc) (Ne.symm hu_abcd.2.2.1) (fun z => ?_)
                rw [← hUe, memNat_unionSorted, hLmem z]
                simp only [memNat, Bool.or_false]
                by_cases z_d : z = d
                · subst z; simp [beq_false_of_ne had.symm, beq_false_of_ne hbd.symm, beq_false_of_ne hu_abcd.2.2.2.symm, beq_false_of_ne (by omega : d ≠ c)]
                · simp [beq_false_of_ne z_d, bne_iff_ne.mpr z_d]; cases z == a <;> cases z == b <;> cases z == c <;> cases z == u <;> rfl
            -- Check which of the 4 subsets is true: if ≤ 1 is true, `chiEval = 0`! If ≥ 2 are true, either `a`/`b` was dropped OR BOTH `c` and `d` were dropped!
            let p0 := has4APList (unionSorted [u1, u2, u3] [u]) = true
            let p1 := has4APList (unionSorted [u0, u2, u3] [u]) = true
            let p2 := has4APList (unionSorted [u0, u1, u3] [u]) = true
            let p3 := has4APList (unionSorted [u0, u1, u2] [u]) = true
            have htot : bInt (has4APList (unionSorted [u0, u1, u2, u3] [u]) = true) =
                bInt (p0 ∨ p1 ∨ p2 ∨ p3) := by
              have hiff : has4APList (unionSorted [u0, u1, u2, u3] [u]) = true ↔ p0 ∨ p1 ∨ p2 ∨ p3 := by
                rw [h5_iff]; simp [hU4, p0, p1, p2, p3]
              unfold bInt
              by_cases hL : has4APList (unionSorted [u0, u1, u2, u3] [u]) = true
              · rw [ite_eq_left hL, ite_eq_left (hiff.mp hL)]
              · rw [ite_eq_right hL, ite_eq_right (fun h => hL (hiff.mpr h))]
            rw [htot]
            have hhit : ∀ (k : Nat) (x : Nat) (L : List Nat), StrictlySorted L → L.length = 3 →
                (∀ z, memNat z L = (memNat z [u0, u1, u2, u3] && (z != x))) →
                memNat x [u0, u1, u2, u3] = true →
                has4APList (unionSorted L [u]) = true →
                (is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨
                (x = c ∧ is4AP3U a b u d = true) ∨ (x = d ∧ is4AP3U a b u c = true) := by
              intro _ x L hLss hLlen hLmem hxin h4L
              have hx_abcd : memNat x [a, b, c, d] = true := by rw [← hmem_U x]; exact hxin
              have hdm := hdrop_map x hx_abcd L hLss hLlen (fun z => by rw [hLmem z, hmem_U z]) h4L
              simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hx_abcd
              rcases hx_abcd with rfl | rfl | rfl | rfl
              · exact Or.inl (hdm.1 rfl)
              · exact Or.inr (Or.inl (hdm.2.1 rfl))
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, hdm.2.2.1 rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, hdm.2.2.2 rfl⟩))
            have h0_hit : p0 → (is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨
                (u0 = c ∧ is4AP3U a b u d = true) ∨ (u0 = d ∧ is4AP3U a b u c = true) :=
              hhit 0 u0 [u1, u2, u3] ⟨h12, h23, trivial⟩ rfl (fun z => by
                by_cases h : z = u0
                · subst z; simp [memNat, beq_false_of_ne (by omega : u0 ≠ u1), beq_false_of_ne (by omega : u0 ≠ u2), beq_false_of_ne (by omega : u0 ≠ u3)]
                · simp [memNat, beq_false_of_ne h, bne_iff_ne.mpr h]) (by simp [memNat])
            have h1_hit : p1 → (is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨
                (u1 = c ∧ is4AP3U a b u d = true) ∨ (u1 = d ∧ is4AP3U a b u c = true) :=
              hhit 1 u1 [u0, u2, u3] ⟨by omega, h23, trivial⟩ rfl (fun z => by
                by_cases h : z = u1
                · subst z; simp [memNat, beq_false_of_ne (by omega : u1 ≠ u0), beq_false_of_ne (by omega : u1 ≠ u2), beq_false_of_ne (by omega : u1 ≠ u3)]
                · simp [memNat, beq_false_of_ne h, bne_iff_ne.mpr h]) (by simp [memNat])
            have h2_hit : p2 → (is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨
                (u2 = c ∧ is4AP3U a b u d = true) ∨ (u2 = d ∧ is4AP3U a b u c = true) :=
              hhit 2 u2 [u0, u1, u3] ⟨h01, by omega, trivial⟩ rfl (fun z => by
                by_cases h : z = u2
                · subst z; simp [memNat, beq_false_of_ne (by omega : u2 ≠ u0), beq_false_of_ne (by omega : u2 ≠ u1), beq_false_of_ne (by omega : u2 ≠ u3)]
                · simp [memNat, beq_false_of_ne h, bne_iff_ne.mpr h]) (by simp [memNat])
            have h3_hit : p3 → (is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨
                (u3 = c ∧ is4AP3U a b u d = true) ∨ (u3 = d ∧ is4AP3U a b u c = true) :=
              hhit 3 u3 [u0, u1, u2] ⟨h01, h12, trivial⟩ rfl (fun z => by
                by_cases h : z = u3
                · subst z; simp [memNat, beq_false_of_ne (by omega : u3 ≠ u0), beq_false_of_ne (by omega : u3 ≠ u1), beq_false_of_ne (by omega : u3 ≠ u2)]
                · cases z == u0 <;> cases z == u1 <;> cases z == u2 <;> simp [memNat, beq_false_of_ne h, bne_iff_ne.mpr h]) (by simp [memNat])
            have hcover2 : (bInt p0 + bInt p1 + bInt p2 + bInt p3 ≥ 2) →
                is4AP22U b u c d = true ∨ is4AP22U a u c d = true ∨
                (is4AP3U a b u c = true ∧ is4AP3U a b u d = true) := by
              intro hge2
              have hpair : ∀ (x y : Nat), x ≠ y →
                  ((is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨ (x = c ∧ is4AP3U a b u d = true) ∨ (x = d ∧ is4AP3U a b u c = true)) →
                  ((is4AP22U b u c d = true) ∨ (is4AP22U a u c d = true) ∨ (y = c ∧ is4AP3U a b u d = true) ∨ (y = d ∧ is4AP3U a b u c = true)) →
                  is4AP22U b u c d = true ∨ is4AP22U a u c d = true ∨ (is4AP3U a b u c = true ∧ is4AP3U a b u d = true) := by
                intro x y hxy hx hy
                rcases hx with h | h | ⟨rfl, hd'⟩ | ⟨rfl, hc'⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · rcases hy with h | h | ⟨hxc, _⟩ | ⟨_, hc'⟩
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact False.elim (hxy hxc.symm)
                  · exact Or.inr (Or.inr ⟨hc', hd'⟩)
                · rcases hy with h | h | ⟨_, hd'⟩ | ⟨hxd, _⟩
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr ⟨hc', hd'⟩)
                  · exact False.elim (hxy hxd.symm)
              by_cases c0 : p0 <;> by_cases c1 : p1 <;> by_cases c2 : p2 <;> by_cases c3 : p3
              all_goals (
                try (simp [bInt, c0, c1, c2, c3] at hge2; try omega)
                try exact hpair u0 u1 (by omega) (h0_hit c0) (h1_hit c1)
                try exact hpair u0 u2 (by omega) (h0_hit c0) (h2_hit c2)
                try exact hpair u0 u3 (by omega) (h0_hit c0) (h3_hit c3)
                try exact hpair u1 u2 (by omega) (h1_hit c1) (h2_hit c2)
                try exact hpair u1 u3 (by omega) (h1_hit c1) (h3_hit c3)
                try exact hpair u2 u3 (by omega) (h2_hit c2) (h3_hit c3))
            by_cases hge2 : bInt p0 + bInt p1 + bInt p2 + bInt p3 ≥ 2
            · have hcov_res := hcover2 hge2
              have habs3 : absInt (bInt (p0 ∨ p1 ∨ p2 ∨ p3) - bInt p0 - bInt p1 - bInt p2 - bInt p3) ≤ 3 := by
                unfold bInt absInt; by_cases c0 : p0 <;> by_cases c1 : p1 <;> by_cases c2 : p2 <;> by_cases c3 : p3 <;> simp [c0, c1, c2, c3]
              have b1 := bInt_nonneg (is4AP3U a b u d = true); have b2 := bInt_nonneg (is4AP3U a b u c = true)
              have b3 := bInt_nonneg (is4AP22U a b c d = true); have b4 := bInt_nonneg (is4AP22U a u c d = true)
              have b5 := bInt_nonneg (is4AP22U b u c d = true); have b6 := Int.mul_nonneg b2 b1
              change absInt (bInt (p0 ∨ p1 ∨ p2 ∨ p3) - bInt p0 - bInt p1 - bInt p2 - bInt p3) ≤ _
              rcases hcov_res with hbu | hau | ⟨hc', hd'⟩
              · rw [bInt_pos hbu]; omega
              · rw [bInt_pos hau]; omega
              · rw [bInt_pos hc', bInt_pos hd']; omega
            · have hzero : bInt (p0 ∨ p1 ∨ p2 ∨ p3) - bInt p0 - bInt p1 - bInt p2 - bInt p3 = 0 := by
                unfold bInt at hge2 ⊢
                by_cases c0 : p0 <;> by_cases c1 : p1 <;> by_cases c2 : p2 <;> by_cases c3 : p3 <;>
                  simp [c0, c1, c2, c3] at hge2 ⊢
              rw [hzero, absInt_zero]; exact hnn_rhs 0 rfl
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hUeq] at hlen4; simp at hlen4
    · -- Case B: Overlap `|I ∩ J| = 1` (`|U| = 3`): `|chiEval| ≤ 15 * bInt (is4AP3U a b u z = true)`!
      have hov : (c = a ∧ d ≠ b) ∨ (d = a ∧ c ≠ b) ∨ (c = b ∧ d ≠ a) ∨ (d = b ∧ c ≠ a) := by omega
      have hcase : ∀ (shared z : Nat),
          ((c = shared ∧ d = z) ∨ (c = z ∧ d = shared)) →
          (shared = a ∨ shared = b) → z ≠ a → z ≠ b →
          absInt (chiEval (fun w => (Row3.two a b).mem w) (fun w => (Row3.two c d).mem w) (fErrU u) (unionRow3 (.two a b) (.two c d))) ≤
          15 * bInt (is4AP3U a b u z = true) := by
        intro shared z hcd_eq hsh hza hzb
        have hs3 := sort3_strict (by omega : a ≠ b) (Ne.symm hza) (Ne.symm hzb)
        match hst : sort3 a b z with
        | (u0, u1, u2) =>
          rw [hst] at hs3
          have hUeq : unionRow3 (.two a b) (.two c d) = [u0, u1, u2] := by
            apply strictlySorted_ext hU_ss (show StrictlySorted [u0, u1, u2] from ⟨hs3.1, hs3.2.1, trivial⟩)
            intro w; unfold unionRow3; rw [memNat_unionSorted, hs3.2.2 w]
            rcases hcd_eq with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rcases hsh with hsh | hsh <;>
              (simp only [Row3.toList, memNat, Bool.or_false, hc, hd, hsh];
               cases w == a <;> cases w == b <;> cases w == z <;> rfl)
          rw [hUeq]
          have hcov : ∀ w ∈ [u0, u1, u2], (Row3.two a b).mem w = true ∨ (Row3.two c d).mem w = true := by
            intro w hw
            have hm : memNat w [u0, u1, u2] = true := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl <;> simp [memNat]
            rw [← hUeq] at hm; unfold unionRow3 at hm
            rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hm; exact hm
          rw [chiEval_len3_zero_sub (fErrU_len_le_2 u) u0 u1 u2 hcov]
          -- Notice `wTake w = 15` ONLY at `w = shared`, and `1` at the other two vertices!
          have hwt : ∀ w, wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) w =
              if w = shared then 15 else 1 := by
            intro w; unfold wTake
            rcases hcd_eq with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rcases hsh with hsh | hsh <;> (
              rw [hc, hd, hsh]
              dsimp only [Row3.mem]
              by_cases ha : w = a <;> by_cases hb : w = b <;> by_cases hz : w = z <;>
                simp_all [beq_false_of_ne] <;> try omega)
          have hprod : wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u0 *
              wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u1 *
              wTake (fun x => (Row3.two a b).mem x) (fun x => (Row3.two c d).mem x) u2 = 15 := by
            rw [hwt u0, hwt u1, hwt u2]
            have hsm : memNat shared [u0, u1, u2] = true := by
              rw [hs3.2.2 shared]; rcases hsh with rfl | rfl <;> simp [memNat]
            simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hsm
            rcases hsm with h | h | h
            · rw [h]; simp [show u1 ≠ u0 by omega, show u2 ≠ u0 by omega]
            · rw [h]; simp [show u0 ≠ u1 by omega, show u2 ≠ u1 by omega]
            · rw [h]; simp [show u0 ≠ u2 by omega, show u1 ≠ u2 by omega]
          rw [hprod]; unfold fErrU
          by_cases huin : memNat u [u0, u1, u2] = true
          · have hl3 : (unionSorted [u0, u1, u2] [u]).length ≤ 3 := by
              have hl := length_unionSorted_singleton [u0, u1, u2] (show StrictlySorted [u0, u1, u2] from ⟨hs3.1, hs3.2.1, trivial⟩) u
              simp only [huin, ↓reduceIte, List.length_cons, List.length_nil] at hl; omega
            simp only [has4APList_len_le_3 hl3, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, absInt_zero]
            exact Int.mul_nonneg (by decide) (bInt_nonneg _)
          · have huf : memNat u [u0, u1, u2] = false := Bool.eq_false_iff.mpr huin
            have hu_abz : u ≠ a ∧ u ≠ b ∧ u ≠ z := by
              rw [hs3.2.2 u] at huf
              simp only [memNat, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huf
              exact ⟨huf.1, huf.2.1, huf.2.2⟩
            cases h4 : has4APList (unionSorted [u0, u1, u2] [u]) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, absInt_zero]; exact Int.mul_nonneg (by decide) (bInt_nonneg _)
            | true =>
              simp only [huf, Bool.false_eq_true, ↓reduceIte, Int.mul_one, absInt_of_nonneg (by decide : (0 : Int) ≤ 15)]
              have h4_ss : StrictlySorted (unionSorted [u0, u1, u2] [u]) := strictlySorted_unionSorted (by trivial)
              have h4_len : (unionSorted [u0, u1, u2] [u]).length = 4 := by
                have hl := length_unionSorted_singleton [u0, u1, u2] (show StrictlySorted [u0, u1, u2] from ⟨hs3.1, hs3.2.1, trivial⟩) u
                simp only [huf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hl; exact hl
              obtain ⟨t, s, hs_p, hUe⟩ := (is4APList_len4_iff h4_ss h4_len).mp h4
              have h3u : is4AP3U a b u z = true :=
                is4AP3U_of_4ap hs_p (by omega) (Ne.symm hu_abz.1) (Ne.symm hu_abz.2.1) hza hzb (Ne.symm hu_abz.2.2)
                  (fun w => by rw [← hUe, memNat_unionSorted, hs3.2.2 w]; simp only [memNat, Bool.or_false]; cases w == a <;> cases w == b <;> cases w == u <;> cases w == z <;> rfl)
              rw [bInt_pos h3u]; decide
      have b1 := bInt_nonneg (is4AP3U a b u d = true); have b2 := bInt_nonneg (is4AP3U a b u c = true)
      have b3 := bInt_nonneg (is4AP22U a b c d = true); have b4 := bInt_nonneg (is4AP22U a u c d = true)
      have b5 := bInt_nonneg (is4AP22U b u c d = true); have b6 := Int.mul_nonneg b2 b1
      rcases hov with ⟨rfl, hdb⟩ | ⟨rfl, hcb⟩ | ⟨rfl, hda⟩ | ⟨rfl, hca⟩
      · have h := hcase c d (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) (by omega) hdb
        simp only [ite_true, show d ≠ c by omega, show c ≠ b by omega, show d ≠ b by omega, ite_false] at *; omega
      · have h := hcase d c (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl) (by omega) hcb
        simp only [ite_true, show c ≠ d by omega, show c ≠ b by omega, show d ≠ b by omega, ite_false] at *; omega
      · have h := hcase c d (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) hda (by omega)
        simp only [ite_true, show c ≠ a by omega, show d ≠ a by omega, show d ≠ c by omega, ite_false] at *; omega
      · have h := hcase d c (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) hca (by omega)
        simp only [ite_true, show c ≠ a by omega, show d ≠ a by omega, show c ≠ d by omega, ite_false] at *; omega

/-! ## Section 6. Row-Sum Bounds & Master Degree-6 Localizing Theorem (`L_3^{loc+}(H_4(N)) ≥ N / 17`) -/

private theorem rowSum_gErr_12_by1 {N a0 a1 a2 a3 x : Nat} :
    sumPairs N (fun c d => absInt (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z)
      (gErr a0 a1 a2 a3) (unionRow3 (.one x) (.two c d)))) ≤ 24 := by
  have hpt : ∀ c d, c < d → d < N →
      absInt (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z)
        (gErr a0 a1 a2 a3) (unionRow3 (.one x) (.two c d))) ≤
      bInt (is4AP22U x a0 c d = true) + bInt (is4AP22U x a1 c d = true) +
      bInt (is4AP22U x a2 c d = true) + bInt (is4AP22U x a3 c d = true) := by
    intro c d hcd _
    have hUlen : (unionRow3 (.one x) (.two c d)).length ≤ 3 := by
      have h1 := length_unionSorted_add_inter [x] [c, d] (by trivial) ⟨hcd, trivial⟩
      change (unionSorted [x] [c, d]).length ≤ 3; simp at h1; omega
    have hlin : chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (gErr a0 a1 a2 a3) (unionRow3 (.one x) (.two c d)) =
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d))
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d))
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.one x) (.two c d))
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.one x) (.two c d)) := by
      unfold gErr
      rw [chiEval_sub, chiEval_sub, chiEval_sub, chiEval_sub, chiEval_mul_const,
          chiEval_eq_zero_of_len_le f4AP_len_le_3 _ hUlen, Int.mul_zero]; omega
    rw [hlin]
    have t0 := (abs_chi_fErrU_12 (x := x) (u := a0) hcd).1
    have t1 := (abs_chi_fErrU_12 (x := x) (u := a1) hcd).1
    have t2 := (abs_chi_fErrU_12 (x := x) (u := a2) hcd).1
    have t3 := (abs_chi_fErrU_12 (x := x) (u := a3) hcd).1
    have ha1 := absInt_sub_le
      (-chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d))
       - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d))
       - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.one x) (.two c d)))
      (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.one x) (.two c d)))
    have ha2 := absInt_sub_le
      (-chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d))
       - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d)))
      (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.one x) (.two c d)))
    have ha3 := absInt_sub_le
      (-chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d)))
      (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d)))
    rw [absInt_neg] at ha3; omega
  have hsum := sumPairs_le hpt
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at hsum
  have s0 := sumPairs_is4AP22U_le_6 N x a0
  have s1 := sumPairs_is4AP22U_le_6 N x a1
  have s2 := sumPairs_is4AP22U_le_6 N x a2
  have s3 := sumPairs_is4AP22U_le_6 N x a3
  omega

private theorem rowSum_gErr_12_by2 {N a0 a1 a2 a3 c d : Nat} (hcd : c < d) :
    sumRange N (fun x => absInt (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z)
      (gErr a0 a1 a2 a3) (unionRow3 (.one x) (.two c d)))) ≤ 8 := by
  have hpt : ∀ x, x < N →
      absInt (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z)
        (gErr a0 a1 a2 a3) (unionRow3 (.one x) (.two c d))) ≤
      bInt (is4AP3U c d a0 x = true) + bInt (is4AP3U c d a1 x = true) +
      bInt (is4AP3U c d a2 x = true) + bInt (is4AP3U c d a3 x = true) := by
    intro x _
    have hUlen : (unionRow3 (.one x) (.two c d)).length ≤ 3 := by
      have h1 := length_unionSorted_add_inter [x] [c, d] (by trivial) ⟨hcd, trivial⟩
      change (unionSorted [x] [c, d]).length ≤ 3; simp at h1; omega
    have hlin : chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (gErr a0 a1 a2 a3) (unionRow3 (.one x) (.two c d)) =
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d))
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d))
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.one x) (.two c d))
        - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.one x) (.two c d)) := by
      unfold gErr
      rw [chiEval_sub, chiEval_sub, chiEval_sub, chiEval_sub, chiEval_mul_const,
          chiEval_eq_zero_of_len_le f4AP_len_le_3 _ hUlen, Int.mul_zero]; omega
    rw [hlin]
    have t0 := (abs_chi_fErrU_12 (x := x) (u := a0) hcd).2
    have t1 := (abs_chi_fErrU_12 (x := x) (u := a1) hcd).2
    have t2 := (abs_chi_fErrU_12 (x := x) (u := a2) hcd).2
    have t3 := (abs_chi_fErrU_12 (x := x) (u := a3) hcd).2
    have ha1 := absInt_sub_le
      (-chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d))
       - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d))
       - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.one x) (.two c d)))
      (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.one x) (.two c d)))
    have ha2 := absInt_sub_le
      (-chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d))
       - chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d)))
      (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.one x) (.two c d)))
    have ha3 := absInt_sub_le
      (-chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.one x) (.two c d)))
      (chiEval (fun z => (Row3.one x).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.one x) (.two c d)))
    rw [absInt_neg] at ha3; omega
  have hsum := sumRange_le hpt
  rw [sumRange_add_fn, sumRange_add_fn, sumRange_add_fn] at hsum
  have s0 := sumRange_is4AP3U_le_2 N c d a0
  have s1 := sumRange_is4AP3U_le_2 N c d a1
  have s2 := sumRange_is4AP3U_le_2 N c d a2
  have s3 := sumRange_is4AP3U_le_2 N c d a3
  omega

private theorem rowSum_fErrU_22_le_204 {N a b u : Nat} (hab : a < b) :
    sumPairs N (fun c d => absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z)
      (fErrU u) (unionRow3 (.two a b) (.two c d)))) ≤ 204 := by
  have hsum := sumPairs_le (N := N) (fun c d hcd _ => abs_chi_fErrU_22 (u := u) hab hcd)
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
      sumPairs_mul_left, sumPairs_mul_left, sumPairs_mul_left, sumPairs_mul_left, sumPairs_mul_left] at hsum
  -- 1) Overlap term: `≤ 2 + 2 = 4` via `sumPairs_fixOne_le` + `sumRange_is4AP3U_le_2`!
  have hov : sumPairs N (fun c d =>
      (if c = a then bInt (is4AP3U a b u d = true) else 0) +
      (if d = a then bInt (is4AP3U a b u c = true) else 0) +
      (if c = b then bInt (is4AP3U a b u d = true) else 0) +
      (if d = b then bInt (is4AP3U a b u c = true) else 0)) ≤ 4 := by
    have hsp : sumPairs N (fun c d =>
        (if c = a then bInt (is4AP3U a b u d = true) else 0) +
        (if d = a then bInt (is4AP3U a b u c = true) else 0) +
        (if c = b then bInt (is4AP3U a b u d = true) else 0) +
        (if d = b then bInt (is4AP3U a b u c = true) else 0)) =
      sumPairs N (fun c d => (if c = a then bInt (is4AP3U a b u d = true) else 0) +
                             (if d = a then bInt (is4AP3U a b u c = true) else 0)) +
      sumPairs N (fun c d => (if c = b then bInt (is4AP3U a b u d = true) else 0) +
                             (if d = b then bInt (is4AP3U a b u c = true) else 0)) := by
      rw [← sumPairs_add_fn]; apply sumPairs_congr; intro c d _ _; omega
    rw [hsp]
    have h1 := sumPairs_fixOne_le (N := N) (u := a) (g := fun w => bInt (is4AP3U a b u w = true)) (fun _ _ => bInt_nonneg _)
    have h2 := sumPairs_fixOne_le (N := N) (u := b) (g := fun w => bInt (is4AP3U a b u w = true)) (fun _ _ => bInt_nonneg _)
    have h3 := sumRange_is4AP3U_le_2 N a b u
    omega
  -- 2) Product term `∑_{c<d} f(c) f(d) ≤ (∑ f)^2 ≤ 4`:
  have hprod : sumPairs N (fun c d => bInt (is4AP3U a b u c = true) * bInt (is4AP3U a b u d = true)) ≤ 4 := by
    let f : Nat → Int := fun w => bInt (is4AP3U a b u w = true)
    have hle : sumPairs N (fun c d => f c * f d) ≤ sumRange N (fun d => sumRange N (fun c => f c * f d)) := by
      unfold sumPairs; apply sumRange_le; intro d hd
      rw [← sumRange_lt_eq (Nat.le_of_lt hd)]
      apply sumRange_le; intro c _
      have hfnn : 0 ≤ f c * f d := Int.mul_nonneg (bInt_nonneg _) (bInt_nonneg _)
      by_cases hcd : c < d
      · rw [ite_eq_left hcd]; exact Int.le_refl _
      · rw [ite_eq_right hcd]; exact hfnn
    have hfac : sumRange N (fun d => sumRange N (fun c => f c * f d)) = sumRange N f * sumRange N f := by
      have h1 : ∀ d, d < N → sumRange N (fun c => f c * f d) = sumRange N f * f d :=
        fun d _ => sumRange_mul_right N f (f d)
      rw [sumRange_congr h1, sumRange_mul_left]
    have h2 : sumRange N f ≤ 2 := sumRange_is4AP3U_le_2 N a b u
    have h0 : 0 ≤ sumRange N f := sumRange_nonneg (fun _ _ => bInt_nonneg _)
    have hsq : sumRange N f * sumRange N f ≤ 2 * 2 := Int.mul_le_mul h2 h2 h0 (by decide)
    exact Int.le_trans hle (hfac.symm ▸ hsq)
  have s_ab := sumPairs_is4AP22U_le_6 N a b
  have s_au := sumPairs_is4AP22U_le_6 N a u
  have s_bu := sumPairs_is4AP22U_le_6 N b u
  -- `15 * 4 + 16 * 6 + 3 * 6 + 3 * 6 + 3 * 4 = 60 + 96 + 18 + 18 + 12 = 204`!
  omega

private theorem rowSum_gErr_22_le_1122 {N a0 a1 a2 a3 a b : Nat} (hab : a < b) :
    sumPairs N (fun c d => absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z)
      (gErr a0 a1 a2 a3) (unionRow3 (.two a b) (.two c d)))) ≤ 1122 := by
  have hpt : ∀ c d, c < d → d < N →
      absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z)
        (gErr a0 a1 a2 a3) (unionRow3 (.two a b) (.two c d))) ≤
      51 * bInt (is4AP22U a b c d = true) +
      absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.two a b) (.two c d))) +
      absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.two a b) (.two c d))) +
      absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.two a b) (.two c d))) +
      absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.two a b) (.two c d))) := by
    intro c d hcd _
    have hlin : chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (gErr a0 a1 a2 a3) (unionRow3 (.two a b) (.two c d)) =
        51 * chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))
        - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.two a b) (.two c d))
        - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.two a b) (.two c d))
        - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.two a b) (.two c d))
        - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.two a b) (.two c d)) := by
      unfold gErr; rw [chiEval_sub, chiEval_sub, chiEval_sub, chiEval_sub, chiEval_mul_const]
    rw [hlin]
    have hf4 := abs_chi_f4AP_22 hab hcd
    have h51 : absInt (51 * chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))) =
        51 * absInt (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))) := by
      unfold absInt; split <;> split <;> omega
    have ha1 := absInt_sub_le
      (51 * chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))
       - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.two a b) (.two c d))
       - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.two a b) (.two c d))
       - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.two a b) (.two c d)))
      (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a3) (unionRow3 (.two a b) (.two c d)))
    have ha2 := absInt_sub_le
      (51 * chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))
       - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.two a b) (.two c d))
       - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.two a b) (.two c d)))
      (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a2) (unionRow3 (.two a b) (.two c d)))
    have ha3 := absInt_sub_le
      (51 * chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d))
       - chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.two a b) (.two c d)))
      (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a1) (unionRow3 (.two a b) (.two c d)))
    have ha4 := absInt_sub_le
      (51 * chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) f4AP (unionRow3 (.two a b) (.two c d)))
      (chiEval (fun z => (Row3.two a b).mem z) (fun z => (Row3.two c d).mem z) (fErrU a0) (unionRow3 (.two a b) (.two c d)))
    omega
  have hsum := sumPairs_le hpt
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_mul_left] at hsum
  have s4 := sumPairs_is4AP22U_le_6 N a b
  have e0 := rowSum_fErrU_22_le_204 (N := N) (u := a0) hab
  have e1 := rowSum_fErrU_22_le_204 (N := N) (u := a1) hab
  have e2 := rowSum_fErrU_22_le_204 (N := N) (u := a2) hab
  have e3 := rowSum_fErrU_22_le_204 (N := N) (u := a3) hab
  -- `51 * 6 + 4 * 204 = 306 + 816 = 1122`!
  omega

/-- **MASTER LOCALIZING PSD THEOREM (`quadLoc2H4_muL3H4_nonneg`):**
    For EVERY `N : Nat`, EVERY 4-AP `(a0, a1, a2, a3)` (`a0 < a1 < a2 < a3 < N`), and EVERY
    test vector `v : Row3 → Int`, `0 ≤ quadLoc2H4 N a0 a1 a2 a3 (muL3H4 N) v`! -/
theorem quadLoc2H4_muL3H4_nonneg {N a0 a1 a2 a3 : Nat}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h3N : a3 < N) (v : Row3 → Int) :
    0 ≤ quadLoc2H4 N a0 a1 a2 a3 (muL3H4 N) v := by
  let W := W3 N (restrictRow2 v)
  -- Step 1: Scale by `34 = 2 * 17` and pass to centered basis `W`!
  have h34 : 34 * quadLoc2H4 N a0 a1 a2 a3 (muL3H4 N) v =
      8 * sumRows2 N (fun I => sumRows2 N (fun J =>
        W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x)
          (fun S => gPos a0 a1 a2 a3 S + 17 - 2 * gErr a0 a1 a2 a3 S) (unionRow3 I J))) := by
    have hpt : ∀ K L : Row3, K.valid N → L.valid N → K.card ≤ 2 → L.card ≤ 2 →
        34 * (v K * v L * locH4Eval a0 a1 a2 a3 (muL3H4 N) (unionRow3 K L)) =
        8 * (v K * v L * (pow17 (6 - (unionRow3 K L).length) *
          (gPos a0 a1 a2 a3 (unionRow3 K L) + 17 - 2 * gErr a0 a1 a2 a3 (unionRow3 K L)))) := by
      intro K L hK hL hKc hLc
      have hU_ss : StrictlySorted (unionRow3 K L) := strictlySorted_unionSorted (strictlySorted_row3_toList hL)
      have hU_len : (unionRow3 K L).length ≤ 4 := by
        have h1 := length_unionSorted_add_inter K.toList L.toList (strictlySorted_row3_toList hK) (strictlySorted_row3_toList hL)
        have hKc' : K.toList.length = K.card := by cases K <;> rfl
        have hLc' : L.toList.length = L.card := by cases L <;> rfl
        unfold unionRow3; omega
      have h17 := locH4Eval_muL3H4_eq (N := N) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) hU_ss hU_len
      have h2g : 2 * (gBern a0 a1 a2 a3 (unionRow3 K L) - gErr a0 a1 a2 a3 (unionRow3 K L)) =
          gPos a0 a1 a2 a3 (unionRow3 K L) + 17 - 2 * gErr a0 a1 a2 a3 (unionRow3 K L) := by
        unfold gBern gPos; omega
      calc 34 * (v K * v L * locH4Eval a0 a1 a2 a3 (muL3H4 N) (unionRow3 K L))
          = 2 * (v K * v L) * (17 * locH4Eval a0 a1 a2 a3 (muL3H4 N) (unionRow3 K L)) := by
              have h34_eq : (34 : Int) = 2 * 17 := rfl; rw [h34_eq]; ac_rfl
        _ = 2 * (v K * v L) * (8 * pow17 (6 - (unionRow3 K L).length) * (gBern a0 a1 a2 a3 (unionRow3 K L) - gErr a0 a1 a2 a3 (unionRow3 K L))) := by rw [h17]
        _ = 8 * (v K * v L * (pow17 (6 - (unionRow3 K L).length) * (2 * (gBern a0 a1 a2 a3 (unionRow3 K L) - gErr a0 a1 a2 a3 (unionRow3 K L))))) := by ac_rfl
        _ = 8 * (v K * v L * (pow17 (6 - (unionRow3 K L).length) * (gPos a0 a1 a2 a3 (unionRow3 K L) + 17 - 2 * gErr a0 a1 a2 a3 (unionRow3 K L)))) := by rw [h2g]
    unfold quadLoc2H4
    rw [← sumRows2_mul_left, sumRows2_congr (fun K _ _ => (sumRows2_mul_left N 34 _).symm),
        sumRows2_congr (fun K hK hKc => sumRows2_congr (fun L hL hLc => hpt K L hK hL hKc hLc)),
        sumRows2_congr (fun K _ _ => sumRows2_mul_left N 8 _), sumRows2_mul_left,
        quad2_centered_eq N (fun S => gPos a0 a1 a2 a3 S + 17 - 2 * gErr a0 a1 a2 a3 S) v]
  -- Step 2: Split centered form into `Q_pos + Q_diag17 - 2 * Q_err`!
  let Qpos := sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gPos a0 a1 a2 a3) (unionRow3 I J)))
  let Qdiag := sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => 17) (unionRow3 I J)))
  let Qerr := sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gErr a0 a1 a2 a3) (unionRow3 I J)))
  have hsplit : sumRows2 N (fun I => sumRows2 N (fun J => W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x)
        (fun S => gPos a0 a1 a2 a3 S + 17 - 2 * gErr a0 a1 a2 a3 S) (unionRow3 I J))) =
      Qpos + Qdiag - 2 * Qerr := by
    have hpt : ∀ I J : Row3,
        W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun S => gPos a0 a1 a2 a3 S + 17 - 2 * gErr a0 a1 a2 a3 S) (unionRow3 I J) =
        W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gPos a0 a1 a2 a3) (unionRow3 I J) +
        W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (fun _ => 17) (unionRow3 I J) -
        2 * (W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gErr a0 a1 a2 a3) (unionRow3 I J)) := by
      intro I J
      rw [chiEval_sub, chiEval_add, chiEval_mul_const, Int.mul_sub, Int.mul_add]
      have : W I * W J * (2 * chiEval (fun x => I.mem x) (fun x => J.mem x) (gErr a0 a1 a2 a3) (unionRow3 I J)) =
          2 * (W I * W J * chiEval (fun x => I.mem x) (fun x => J.mem x) (gErr a0 a1 a2 a3) (unionRow3 I J)) := by ac_rfl
      rw [this]
    rw [sumRows2_congr (fun I _ _ => sumRows2_congr (fun J _ _ => hpt I J)),
        sumRows2_congr (fun I _ _ => sumRows2_sub N _ _), sumRows2_sub,
        sumRows2_congr (fun I _ _ => sumRows2_add N _ _), sumRows2_add,
        sumRows2_congr (fun I _ _ => sumRows2_mul_left N 2 _), sumRows2_mul_left]
  have hQpos : 0 ≤ Qpos := quad2_gPos_nonneg h01 h12 h23 h3N W
  -- Step 3: Exact formula for `Qdiag = 17 W_0^2 + 272 ∑ W_1^2 + 4352 ∑ W_2^2`!
  have hQdiag : Qdiag = 17 * (W .empty * W .empty) +
      272 * sumRange N (fun i => W (.one i) * W (.one i)) +
      4352 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
    dsimp only [Qdiag]
    rw [sumRows2_congr (fun I hI hIc => sumRows2_congr (fun J hJ _ => congrArg (W I * W J * ·) (chiEval_const_row 17 hI hJ hIc)))]
    unfold sumRows2; dsimp only [diagRow2Scale]
    have hE0 : W .empty * W .empty * 17 +
        sumRange N (fun j => W .empty * W (.one j) * 0) +
        sumPairs N (fun c d => W .empty * W (.two c d) * 0) = 17 * (W .empty * W .empty) := by
      rw [sumRange_eq_zero (fun _ _ => Int.mul_zero _), sumPairs_eq_zero (fun _ _ _ _ => Int.mul_zero _)]; ac_rfl
    have hO0 : sumRange N (fun i =>
        W (.one i) * W .empty * 0 +
        sumRange N (fun j => W (.one i) * W (.one j) * (if Row3.one i = Row3.one j then 16 * 17 else 0)) +
        sumPairs N (fun c d => W (.one i) * W (.two c d) * 0)) =
        272 * sumRange N (fun i => W (.one i) * W (.one i)) := by
      rw [← sumRange_mul_left]; apply sumRange_congr; intro i hi
      rw [Int.mul_zero, Int.zero_add, sumPairs_eq_zero (fun _ _ _ _ => Int.mul_zero _), Int.add_zero]
      have hc : ∀ j, j < N → W (.one i) * W (.one j) * (if Row3.one i = Row3.one j then 16 * 17 else 0) =
          if j = i then 272 * (W (.one i) * W (.one j)) else 0 := by
        intro j _; by_cases hji : j = i
        · subst hji; simp; ac_rfl
        · have hne : Row3.one i ≠ Row3.one j := fun h => by cases h; exact hji rfl
          rw [ite_eq_right hne, ite_eq_right hji, Int.mul_zero]
      rw [sumRange_congr hc, sumRange_single hi]
    have hP0 : sumPairs N (fun a b =>
        W (.two a b) * W .empty * 0 +
        sumRange N (fun j => W (.two a b) * W (.one j) * 0) +
        sumPairs N (fun c d => W (.two a b) * W (.two c d) * (if Row3.two a b = Row3.two c d then 256 * 17 else 0))) =
        4352 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
      rw [← sumPairs_mul_left]; apply sumPairs_congr; intro a b hab hb
      rw [Int.mul_zero, Int.zero_add, sumRange_eq_zero (fun _ _ => Int.mul_zero _), Int.zero_add]
      have hc : ∀ c d, c < d → d < N →
          W (.two a b) * W (.two c d) * (if Row3.two a b = Row3.two c d then 256 * 17 else 0) =
          if c = a ∧ d = b then 4352 * (W (.two a b) * W (.two c d)) else 0 := by
        intro c d _ _; by_cases hcd : c = a ∧ d = b
        · rcases hcd with ⟨rfl, rfl⟩; simp; ac_rfl
        · have hne : Row3.two a b ≠ Row3.two c d := fun h => by cases h; exact hcd ⟨rfl, rfl⟩
          rw [ite_eq_right hne, ite_eq_right hcd, Int.mul_zero]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    have hE1 : W .empty * W .empty * (if Row3.empty = Row3.empty then 17 else 0) +
        sumRange N (fun j => W .empty * W (.one j) * (if Row3.empty = Row3.one j then 17 else 0)) +
        sumPairs N (fun c d => W .empty * W (.two c d) * (if Row3.empty = Row3.two c d then 17 else 0)) =
        17 * (W .empty * W .empty) := by simpa using hE0
    have hO1 : sumRange N (fun i =>
        W (.one i) * W .empty * (if Row3.one i = Row3.empty then 16 * 17 else 0) +
        sumRange N (fun j => W (.one i) * W (.one j) * (if Row3.one i = Row3.one j then 16 * 17 else 0)) +
        sumPairs N (fun c d => W (.one i) * W (.two c d) * (if Row3.one i = Row3.two c d then 16 * 17 else 0))) =
        272 * sumRange N (fun i => W (.one i) * W (.one i)) := by simpa using hO0
    have hP1 : sumPairs N (fun a b =>
        W (.two a b) * W .empty * (if Row3.two a b = Row3.empty then 256 * 17 else 0) +
        sumRange N (fun j => W (.two a b) * W (.one j) * (if Row3.two a b = Row3.one j then 256 * 17 else 0)) +
        sumPairs N (fun c d => W (.two a b) * W (.two c d) * (if Row3.two a b = Row3.two c d then 256 * 17 else 0))) =
        4352 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by simpa using hP0
    rw [hE1, hO1, hP1]
  -- Step 4: Expand `Qerr = 2 * S12 + S22` (all rows of size ≤ 2 union vanish identically!)!
  let chiG := fun I J : Row3 => chiEval (fun x => I.mem x) (fun x => J.mem x) (gErr a0 a1 a2 a3) (unionRow3 I J)
  have hchiG_le2 : ∀ I J : Row3, I.valid N → J.valid N → (unionRow3 I J).length ≤ 2 → chiG I J = 0 := by
    intro I J _ _ hlen
    dsimp only [chiG]; unfold gErr
    rw [chiEval_sub, chiEval_sub, chiEval_sub, chiEval_sub, chiEval_mul_const,
        chiEval_eq_zero_of_len_le f4AP_len_le_3 _ (by omega),
        chiEval_eq_zero_of_len_le (fErrU_len_le_2 a0) _ hlen,
        chiEval_eq_zero_of_len_le (fErrU_len_le_2 a1) _ hlen,
        chiEval_eq_zero_of_len_le (fErrU_len_le_2 a2) _ hlen,
        chiEval_eq_zero_of_len_le (fErrU_len_le_2 a3) _ hlen]; decide
  let S12 := sumRange N (fun x => sumPairs N (fun c d => W (.one x) * W (.two c d) * chiG (.one x) (.two c d)))
  let S22 := sumPairs N (fun a b => sumPairs N (fun c d => W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d)))
  have hQerr_eq : Qerr = 2 * S12 + S22 := by
    dsimp only [Qerr, S12, S22]; unfold sumRows2; dsimp only
    have hE0 : W .empty * W .empty * chiG .empty .empty +
        sumRange N (fun j => W .empty * W (.one j) * chiG .empty (.one j)) +
        sumPairs N (fun c d => W .empty * W (.two c d) * chiG .empty (.two c d)) = 0 := by
      rw [hchiG_le2 .empty .empty trivial trivial (by decide),
          sumRange_eq_zero (fun j hj => by rw [hchiG_le2 .empty (.one j) trivial hj (by simp [unionRow3, Row3.toList, unionSorted]), Int.mul_zero]),
          sumPairs_eq_zero (fun c d hcd hd => by rw [hchiG_le2 .empty (.two c d) trivial ⟨hcd, hd⟩ (by simp [unionRow3, Row3.toList, unionSorted]), Int.mul_zero])]; simp
    have hO0 : sumRange N (fun i =>
        W (.one i) * W .empty * chiG (.one i) .empty +
        sumRange N (fun j => W (.one i) * W (.one j) * chiG (.one i) (.one j)) +
        sumPairs N (fun c d => W (.one i) * W (.two c d) * chiG (.one i) (.two c d))) =
        sumRange N (fun i => sumPairs N (fun c d => W (.one i) * W (.two c d) * chiG (.one i) (.two c d))) := by
      apply sumRange_congr; intro i hi
      have h1 : (unionRow3 (.one i) .empty).length ≤ 2 := by simp [unionRow3, Row3.toList, unionSorted, insSorted]
      have h2 : ∀ j, j < N → (unionRow3 (.one i) (.one j)).length ≤ 2 := fun j _ => by
        have hlen := length_unionSorted_add_inter [i] [j] (by trivial) (by trivial)
        change (unionSorted [i] [j]).length ≤ 2; simp at hlen; omega
      rw [hchiG_le2 (.one i) .empty hi trivial h1, Int.mul_zero, Int.zero_add,
          sumRange_eq_zero (fun j hj => by rw [hchiG_le2 (.one i) (.one j) hi hj (h2 j hj), Int.mul_zero]), Int.zero_add]
    have hP0 : sumPairs N (fun a b =>
        W (.two a b) * W .empty * chiG (.two a b) .empty +
        sumRange N (fun j => W (.two a b) * W (.one j) * chiG (.two a b) (.one j)) +
        sumPairs N (fun c d => W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d))) =
        sumRange N (fun i => sumPairs N (fun c d => W (.one i) * W (.two c d) * chiG (.one i) (.two c d))) +
        sumPairs N (fun a b => sumPairs N (fun c d => W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d))) := by
      have hsub : ∀ a b, a < b → b < N →
          W (.two a b) * W .empty * chiG (.two a b) .empty +
          sumRange N (fun j => W (.two a b) * W (.one j) * chiG (.two a b) (.one j)) +
          sumPairs N (fun c d => W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d)) =
          sumRange N (fun j => W (.one j) * W (.two a b) * chiG (.one j) (.two a b)) +
          sumPairs N (fun c d => W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d)) := by
        intro a b hab hb
        have h1 : (unionRow3 (.two a b) .empty).length ≤ 2 := by
          have : unionRow3 (.two a b) .empty = [a, b] := by
            apply strictlySorted_ext (strictlySorted_unionSorted (by trivial : StrictlySorted [])) (show StrictlySorted [a, b] from ⟨hab, trivial⟩)
            intro z; rw [memNat_unionSorted]; simp [Row3.toList, memNat]
          rw [this]; simp
        rw [hchiG_le2 (.two a b) .empty ⟨hab, hb⟩ trivial h1, Int.mul_zero, Int.zero_add]
        congr 1; apply sumRange_congr; intro j hj
        dsimp only [chiG]
        rw [chiEval_row_symm (gErr a0 a1 a2 a3) (show (Row3.two a b).valid N from ⟨hab, hb⟩) (show (Row3.one j).valid N from hj), Int.mul_comm (W (.two a b))]
      rw [sumPairs_congr hsub, sumPairs_add_fn, sumPairs_swap_sumRange]
    change (W .empty * W .empty * chiG .empty .empty +
            sumRange N (fun j => W .empty * W (.one j) * chiG .empty (.one j)) +
            sumPairs N (fun c d => W .empty * W (.two c d) * chiG .empty (.two c d))) +
           sumRange N (fun i =>
            W (.one i) * W .empty * chiG (.one i) .empty +
            sumRange N (fun j => W (.one i) * W (.one j) * chiG (.one i) (.one j)) +
            sumPairs N (fun c d => W (.one i) * W (.two c d) * chiG (.one i) (.two c d))) +
           sumPairs N (fun a b =>
            W (.two a b) * W .empty * chiG (.two a b) .empty +
            sumRange N (fun j => W (.two a b) * W (.one j) * chiG (.two a b) (.one j)) +
            sumPairs N (fun c d => W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d))) = _
    rw [hE0, hO0, hP0]; omega
  -- Step 5: AM-GM domination of `2 * (2 * S12)` and `2 * S22`!
  -- (5a) `4 * S12 ≤ 24 * ∑ W_1^2 + 128 * ∑ W_2^2` via `amgm_4` (`λ = 4`: `8 * x y c ≤ |c| x^2 + 16 |c| y^2`):
  have hS12 : 4 * S12 ≤ 12 * sumRange N (fun i => W (.one i) * W (.one i)) +
      64 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
    have hpt : ∀ x, x < N → ∀ c d, c < d → d < N →
        8 * (W (.one x) * W (.two c d) * chiG (.one x) (.two c d)) ≤
        absInt (chiG (.one x) (.two c d)) * (W (.one x) * W (.one x)) +
        16 * absInt (chiG (.one x) (.two c d)) * (W (.two c d) * W (.two c d)) := by
      intro x _ c d _ _
      have ha := amgm_4 (-chiG (.one x) (.two c d)) (W (.one x)) (W (.two c d))
      rw [absInt_neg] at ha; have hn : W (.one x) * W (.two c d) * -chiG (.one x) (.two c d) = -(W (.one x) * W (.two c d) * chiG (.one x) (.two c d)) := Int.mul_neg _ _
      rw [hn] at ha; omega
    have hsum := sumRange_le (N := N) (fun x hx => sumPairs_le (N := N) (fun c d hcd hd => hpt x hx c d hcd hd))
    rw [sumRange_congr (fun x _ => sumPairs_mul_left N 8 _), sumRange_mul_left,
        sumRange_congr (fun x _ => sumPairs_add_fn N _ _), sumRange_add_fn] at hsum
    have h1 : sumRange N (fun x => sumPairs N (fun c d => absInt (chiG (.one x) (.two c d)) * (W (.one x) * W (.one x)))) ≤
        24 * sumRange N (fun x => W (.one x) * W (.one x)) := by
      rw [← sumRange_mul_left]; apply sumRange_le; intro x _
      rw [sumPairs_congr (fun c d _ _ => Int.mul_comm _ _), sumPairs_mul_left]
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_gErr_12_by1 (N := N) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (x := x)) (sq_nonneg (W (.one x)))
      rw [Int.mul_comm _ 24] at hm; exact hm
    have h2 : sumRange N (fun x => sumPairs N (fun c d => 16 * absInt (chiG (.one x) (.two c d)) * (W (.two c d) * W (.two c d)))) ≤
        128 * sumPairs N (fun c d => W (.two c d) * W (.two c d)) := by
      rw [← sumPairs_swap_sumRange, ← sumPairs_mul_left]; apply sumPairs_le; intro c d hcd _
      have hrew : ∀ x, x < N → 16 * absInt (chiG (.one x) (.two c d)) * (W (.two c d) * W (.two c d)) =
          16 * (W (.two c d) * W (.two c d)) * absInt (chiG (.one x) (.two c d)) := fun _ _ => by ac_rfl
      rw [sumRange_congr hrew, sumRange_mul_left]
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_gErr_12_by2 (N := N) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) hcd)
        (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) (sq_nonneg (W (.two c d))))
      have heq : 16 * (W (.two c d) * W (.two c d)) * 8 = 128 * (W (.two c d) * W (.two c d)) := by
        have : (16 : Int) * 8 = 128 := rfl; rw [← this]; ac_rfl
      dsimp only [chiG]
      exact Int.le_trans hm (by rw [heq]; exact Int.le_refl _)
    omega
  -- (5b) `2 * S22 ≤ 2244 * ∑ W_2^2` via `amgm_sym`:
  have hS22 : 2 * S22 ≤ 2244 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
    have hpt : ∀ a b, a < b → b < N → ∀ c d, c < d → d < N →
        2 * (W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d)) ≤
        absInt (chiG (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)) +
        absInt (chiG (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)) := by
      intro a b _ _ c d _ _
      have ha := amgm_sym (-chiG (.two a b) (.two c d)) (W (.two a b)) (W (.two c d))
      rw [absInt_neg] at ha; have hn : W (.two a b) * W (.two c d) * -chiG (.two a b) (.two c d) = -(W (.two a b) * W (.two c d) * chiG (.two a b) (.two c d)) := Int.mul_neg _ _
      rw [hn] at ha; omega
    have hsum := sumPairs_le (N := N) (fun a b hab hb => sumPairs_le (N := N) (fun c d hcd hd => hpt a b hab hb c d hcd hd))
    rw [sumPairs_congr (fun a b _ _ => sumPairs_mul_left N 2 _), sumPairs_mul_left,
        sumPairs_congr (fun a b _ _ => sumPairs_add_fn N _ _), sumPairs_add_fn] at hsum
    have h1 : sumPairs N (fun a b => sumPairs N (fun c d => absInt (chiG (.two a b) (.two c d)) * (W (.two a b) * W (.two a b)))) ≤
        1122 * sumPairs N (fun a b => W (.two a b) * W (.two a b)) := by
      rw [← sumPairs_mul_left]; apply sumPairs_le; intro a b hab _
      rw [sumPairs_congr (fun c d _ _ => Int.mul_comm _ _), sumPairs_mul_left]
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_gErr_22_le_1122 (N := N) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) hab) (sq_nonneg (W (.two a b)))
      rw [Int.mul_comm _ 1122] at hm; exact hm
    have h2 : sumPairs N (fun a b => sumPairs N (fun c d => absInt (chiG (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)))) ≤
        1122 * sumPairs N (fun c d => W (.two c d) * W (.two c d)) := by
      rw [sumPairs_swap_sumPairs, ← sumPairs_mul_left]; apply sumPairs_le; intro c d hcd hd
      have hsym : ∀ a b, a < b → b < N →
          absInt (chiG (.two a b) (.two c d)) * (W (.two c d) * W (.two c d)) =
          (W (.two c d) * W (.two c d)) * absInt (chiG (.two c d) (.two a b)) := by
        intro a b hab hb
        dsimp only [chiG]
        rw [chiEval_row_symm (gErr a0 a1 a2 a3) (show (Row3.two a b).valid N from ⟨hab, hb⟩) (show (Row3.two c d).valid N from ⟨hcd, hd⟩),
            Int.mul_comm]
      rw [sumPairs_congr hsym, sumPairs_mul_left]
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_gErr_22_le_1122 (N := N) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) hcd) (sq_nonneg (W (.two c d)))
      rw [Int.mul_comm _ 1122] at hm; exact hm
    omega
  -- Step 6: Combine (`12 ≤ 272` on `W_1^2` and `64 + 2244 = 2308 ≤ 4352` on `W_2^2`)!
  have hW0_nn : 0 ≤ W .empty * W .empty := sq_nonneg _
  have hW1_nn : 0 ≤ sumRange N (fun i => W (.one i) * W (.one i)) := sumRange_nonneg (fun _ _ => sq_nonneg _)
  have hW2_nn : 0 ≤ sumPairs N (fun a b => W (.two a b) * W (.two a b)) := sumPairs_nonneg (fun _ _ _ _ => sq_nonneg _)
  rw [hsplit, hQdiag, hQerr_eq] at h34
  omega

/-- **HEADLINE THEOREM (`lasserre3_H4_loc_barrier_seventeenth_all_N`):**
    For EVERY `N : Nat`, the EXACT Degree-6 SoS witness `muL3H4 N` (`D17 = 193,100,552`)
    satisfies FULL LOCALIZING Order-3 Lasserre feasibility `FeasibleL3LocH4 N D17 (muL3H4 N)`
    (BOTH `M_3(μ) ⪰ 0` AND ALL Order-2 4-AP localizing matrices `M_2(g_e · μ) ⪰ 0`)
    with exact objective `N / 17`, proving **`L_3^{loc+}(H_4(N)) ≥ N / 17`** with zero loss! -/
theorem lasserre3_H4_loc_barrier_seventeenth_all_N (N : Nat) :
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleL3LocH4 N D μ ∧
      17 * sumRange N (fun i => μ [i]) = (N : Int) * D :=
  ⟨D17, muL3H4 N,
   ⟨muL3H4_feasibleL3H4 N, fun a d hd hbound v =>
      quadLoc2H4_muL3H4_nonneg (by omega) (by omega) (by omega) hbound v⟩,
   muL3H4_objective N⟩

/-- Non-vacuity witness at `N = 1000`: full localizing `FeasibleL3LocH4` with value `1000 / 17`. -/
theorem subkrawtchouk_h4_loc_nonvacuity :
    FeasibleL3LocH4 1000 193100552 (muL3H4 1000) ∧
    sumRange 1000 (fun i => muL3H4 1000 [i]) = 11358856000 :=
  ⟨⟨lasserre3_H4_nonvacuity.1, fun a d hd hbound v =>
      quadLoc2H4_muL3H4_nonneg (by omega) (by omega) (by omega) hbound v⟩,
   lasserre3_H4_nonvacuity.2⟩

end SubKrawtchoukH4Loc


