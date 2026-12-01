/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), round 4, 30 Nov 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokStatements.lean : Lean statements of the main results of the paper series (P1 §5), so that every
major statement has a formal version. Conventions:
* `theorem` = proved here (no `sorry`);
* `def Stmt_… : Prop` = the statement, formalized but NOT proved here (no `sorry` is used; a proof would
  be a term of that type). Each docstring says where the informal proof or certificate lives.
Bounded-difference objects follow P1 §3: `BDFree k D S` (no k-term progression with common difference
in [1, D]), `f k D n` (largest such S ⊆ {0,…,n-1}) and `beta k D = lim f(n)/n`.
-/
import Mathlib
import FV142BridgeB

open Filter Topology

namespace GrokStmt

open FV142B

/-- No k-term progression a, a+d, …, a+(k-1)d with 1 ≤ d ≤ D inside S. -/
def BDFree (k D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 1 ≤ d → d ≤ D → ¬ ∀ i < k, a + i * d ∈ S

/-- f_{k,D}(n): the largest size of a `BDFree k D` subset of {0,…,n-1}. -/
noncomputable def f (k D n : ℕ) : ℕ :=
  sSup {c | ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ BDFree k D S ∧ S.card = c}

theorem f_bdd (k D n : ℕ) :
    BddAbove {c | ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ BDFree k D S ∧ S.card = c} :=
  ⟨n, by rintro c ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS⟩

theorem BDFree.mono {k D : ℕ} {S T : Finset ℕ} (h : BDFree k D S) (hT : T ⊆ S) : BDFree k D T :=
  fun a d h1 h2 hall => h a d h1 h2 fun i hi => hT (hall i hi)

/-- P1 Lemma 5.1, first half: f_{k,D} is subadditive. -/
theorem f_subadditive (k D : ℕ) : Subadditive (fun n => (f k D n : ℝ)) := by
  classical
  intro m n
  have key : f k D (m + n) ≤ f k D m + f k D n := by
    apply csSup_le'
    rintro c ⟨S, hS, hfree, rfl⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x < m)
    have h1 : (S.filter (fun x => x < m)).card ≤ f k D m := by
      apply le_csSup (f_bdd k D m)
      refine ⟨_, fun x hx => ?_, hfree.mono (Finset.filter_subset _ _), rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hinj : Set.InjOn (· - m) ((S.filter (fun x => ¬ x < m) : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      omega
    have h2 : (S.filter (fun x => ¬ x < m)).card ≤ f k D n := by
      rw [← Finset.card_image_of_injOn hinj]
      apply le_csSup (f_bdd k D n)
      refine ⟨_, fun y hy => ?_, ?_, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have := Finset.mem_range.mp (hS (Finset.mem_filter.mp hx).1)
        have := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
      · intro a d h1 h2 hall
        apply hfree (a + m) d h1 h2
        intro i hi
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall i hi)
        have hxm := (Finset.mem_filter.mp hx).2
        have : a + m + i * d = x := by omega
        rw [this]
        exact (Finset.mem_filter.mp hx).1
    omega
  show (f k D (m + n) : ℝ) ≤ (f k D m : ℝ) + (f k D n : ℝ)
  exact_mod_cast key

theorem f_le (k D n : ℕ) : f k D n ≤ n :=
  csSup_le' (by rintro c ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS)

/-- β_k(D) := lim_n f_{k,D}(n)/n (Fekete limit; equals the infimum). -/
noncomputable def beta (k D : ℕ) : ℝ := (f_subadditive k D).lim

/-- P1 Lemma 5.1: the limit exists and equals inf_n f(n)/n. -/
theorem tendsto_beta (k D : ℕ) :
    Tendsto (fun n => (f k D n : ℝ) / n) atTop (𝓝 (beta k D)) :=
  (f_subadditive k D).tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

theorem beta_le_div (k D : ℕ) {n : ℕ} (hn : n ≠ 0) : beta k D ≤ (f k D n : ℝ) / n :=
  (f_subadditive k D).lim_le_div ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩ hn

/-- For m ≤ 2D+1 every 3-term progression in {0,…,m-1} has difference ≤ D, so f_{3,D}(m) ≤ r_3(m). -/
theorem f_three_le_maxCard {D m : ℕ} (hm : m ≤ 2 * D + 1) : f 3 D m ≤ maxCard 3 m := by
  classical
  rw [maxCard_eq_extremalNumber (by norm_num)]
  apply csSup_le'
  rintro c ⟨S, hS, hfree, rfl⟩
  have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun x y h => by simpa using h
  rw [← Finset.card_image_of_injective S hinj]
  unfold OAI.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (hS hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨a, d, hd, hall⟩
    have mem : ∀ i < 3, a + i * d - 1 ∈ S ∧ 1 ≤ a + i * d := by
      intro i hi
      have h := hall i hi
      rw [Finset.coe_image] at h
      obtain ⟨y, hy, hya⟩ := h
      simp only at hya
      refine ⟨?_, by omega⟩
      rw [← hya]
      simpa using hy
    obtain ⟨h0, h0'⟩ := mem 0 (by norm_num)
    obtain ⟨h2, h2'⟩ := mem 2 (by norm_num)
    have hr := Finset.mem_range.mp (hS h2)
    apply hfree (a - 1) d hd (by omega)
    intro i hi
    obtain ⟨hm', hm''⟩ := mem i hi
    have : a - 1 + i * d = a + i * d - 1 := by omega
    rw [this]
    exact hm'

/-- P1 Theorem 5.3, upper half (proved): β_3(D) ≤ r_3(m)/m for 1 ≤ m ≤ 2D+1. -/
theorem sandwich_upper {D m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2 * D + 1) :
    beta 3 D ≤ (maxCard 3 m : ℝ) / m := by
  have h1 := beta_le_div 3 D (n := m) (by omega)
  have h2 : (f 3 D m : ℝ) ≤ maxCard 3 m := by exact_mod_cast f_three_le_maxCard hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  calc beta 3 D ≤ (f 3 D m : ℝ) / m := h1
    _ ≤ (maxCard 3 m : ℝ) / m := div_le_div_of_nonneg_right h2 hmpos.le

/-! ## Statements not proved here (each is a `Prop`; no `sorry`) -/

/-- P1 Theorem 5.3 (sandwich), formal statement: for D ≥ 1, every n and every m with 1 ≤ m ≤ 2D+1,
r_3(n)/(n+D) ≤ β_3(D) ≤ r_3(m)/m. Paper proof in P1 §5. -/
def Stmt_Thm5_3 : Prop :=
  ∀ D : ℕ, 1 ≤ D → (∀ n : ℕ, (maxCard 3 n : ℝ) / (n + D) ≤ beta 3 D) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 2 * D + 1 → beta 3 D ≤ (maxCard 3 m : ℝ) / m)

/-- P1 Lemma 5.2 / Theorem 5.4 (finite certificate inequality), formal statement for one certificate:
q·f_{k,D}(n) ≤ p·n + M for all n. The β-ladder certificates (grok-dossier/lab/prefix_cert, Astra, Neon)
are instances; e.g. `Stmt_Cert 4 22 13 31 178` is GR205. Kernel-checking certificates of 10^7 states is
out of reach; small ones exist in lab/atlas_review_20261130/StrictPrefix28.lean. -/
def Stmt_Cert (k D p q M : ℕ) : Prop := ∀ n : ℕ, q * f k D n ≤ p * n + M

/-- P1 Theorem 5.5 (no power law for β_3): β_3(D) = D^{-o(1)}, i.e. log β_3(D) / log D → 0. -/
def Stmt_Thm5_5 : Prop :=
  Tendsto (fun D : ℕ => Real.log (beta 3 D) / Real.log D) atTop (𝓝 0)

/-- P1 Proposition 5.8 with θ = 1/6 (Raghavan, unrefereed): r_3(N)/r_m(N) → 0 for every m ≥ 65,
under the hypothesis `FV142V.RaghavanBound`. -/
def Stmt_Prop5_8 : Prop :=
  ∀ m : ℕ, 65 ≤ m → Tendsto (fun N => (maxCard 3 N : ℝ) / maxCard m N) atTop (𝓝 0)

/-- P1 Corollary 5.9: some 3 ≤ j ≤ 64 has liminf r_j/r_{j+1} = 0 (conditional on Prop 5.8). -/
def Stmt_Cor5_9 : Prop :=
  ∃ j, 3 ≤ j ∧ j ≤ 64 ∧ ∀ ε > (0 : ℝ), ∃ᶠ N in atTop, (maxCard j N : ℝ) ≤ ε * maxCard (j + 1) N

/-- P1 Proposition 5.16 (opposite regime): for k ≥ 3 and 1 ≤ N ≤ 2k, the exact value of r_k(N).
Finite instances (k ≤ 5) are kernel-checked in grok-dossier/lean-core/GrokFinite.lean (for the
computable `rk`, not for `maxCard`). -/
def Stmt_Prop5_16 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 1 ≤ N → N ≤ 2 * k →
    maxCard k N = if N < k then N
      else if N ≤ 2 * k - 2 ∨ (N = 2 * k - 1 ∧ k % 2 = 1) then N - 1 else N - 2

end GrokStmt

#print axioms GrokStmt.f_subadditive
#print axioms GrokStmt.tendsto_beta
#print axioms GrokStmt.beta_le_div
#print axioms GrokStmt.sandwich_upper
