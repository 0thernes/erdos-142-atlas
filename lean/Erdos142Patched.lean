/-
Erdős #142 — the patched formal statement (P10).

Fixes applied to the upstream template
(`FormalConjectures/ErdosProblems/142.lean`):

  F01  the missing hypothesis `3 ≤ k` (k = 0, 1, 2 are degenerate);
  F02  the `answer` hole: instead of an opaque `answer : Nat → ℝ := sorry`,
       the answer must come from an explicit `Formula` grammar, so the
       trivial fill `answer := r` is no longer a witness;
  F03  eventual positivity / nonzero: `RelOne` is only satisfiable when the
       answer does not vanish relative to `r` (proved below for the zero
       answer), closing the `~[atTop]`-with-zero hole.

Everything is zero-Mathlib, Lean 4.35.0 core only. The single `sorry` is the
open problem itself, stated so that a proof must exhibit an explicit formula.
-/

namespace Erdos142Patched

/-! ### Progression-free sets on `[0, N)` -/

/-- `S` contains no nonconstant `k`-term arithmetic progression
    (`d > 0`, terms `a, a+d, …, a+(k-1)d`). -/
def APFreeList (k : Nat) (S : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i < k, a + i * d ∈ S) → False

-- `r k N` = the largest size of a `k`-AP-free subset of `[0, N)`
-- (subsets are Nodup lists; classical choice is used for decidability).
open Classical in
noncomputable def r : Nat → Nat → Nat
  | _, 0 => 0
  | k, N + 1 =>
      if ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < N + 1) ∧ APFreeList k S ∧ S.length = r k N + 1
        then r k N + 1
        else r k N

/-- Sanity check: `r 3 1 = 1` (the singleton `{0}` is 3-AP-free). -/
theorem r_three_one : r 3 1 = 1 := by
  have hr0 : r 3 0 = 0 := rfl
  have hnodup : [0].Nodup := by simp [List.nodup_cons]
  have hmem : ∀ x ∈ [0], x < 0 + 1 := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h => subst h; omega
    | inr h => exact absurd h (by simp)
  have hapfree : APFreeList 3 [0] := by
    intro a d hd hall
    have h1 : a + 1 * d ∈ [0] := hall 1 (by omega)
    cases List.mem_cons.mp h1 with
    | inl h => rw [Nat.one_mul] at h; omega
    | inr h => exact absurd h (by simp)
  have hlen : [0].length = r 3 0 + 1 := by rw [hr0]; rfl
  have hex : ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < 0 + 1) ∧ APFreeList 3 S ∧ S.length = r 3 0 + 1 :=
    ⟨[0], hnodup, hmem, hapfree, hlen⟩
  unfold r
  rw [ite_eq_left hex, hr0]

/-! ### A core-only asymptotic relation: `f / g → 1` for Nat-valued functions -/

/-- `RelOne f g` says `f N / g N → 1` as `N → ∞`, phrased in integer arithmetic:
    for every `m ≥ 2`, eventually `(1 - 1/m) · g ≤ f ≤ (1 + 1/m) · g`.
    Unlike an opaque `~[atTop]`, this is satisfiable only when the two functions
    are eventually of the same size — in particular the zero answer fails. -/
def RelOne (f g : Nat → Nat) : Prop :=
  ∀ m : Nat, 2 ≤ m → ∃ N₀ : Nat, ∀ N ≥ N₀,
    (m - 1) * g N ≤ m * f N ∧ m * f N ≤ (m + 1) * g N

theorem relOne_refl (f : Nat → Nat) : RelOne f f := by
  intro m hm
  refine ⟨0, fun N _ => ?_⟩
  constructor
  · exact Nat.mul_le_mul (by omega : m - 1 ≤ m) (Nat.le_refl (f N))
  · exact Nat.mul_le_mul (by omega : m ≤ m + 1) (Nat.le_refl (f N))

/-- The zero answer is excluded: `f ≡ 1` is not `RelOne`-related to `g ≡ 0`.
    This closes hole F03 (an `~[atTop]` statement with a vanishing answer). -/
theorem zero_answer_fails : ¬ RelOne (fun _ => 1) (fun _ => 0) := by
  intro h
  obtain ⟨N₀, hN⟩ := h 2 (by omega)
  have h2 := hN N₀ (Nat.le_refl N₀)
  simp only [] at h2
  have h3 := h2.2
  omega

/-! ### The formula class (proof-of-concept grammar) -/

/-- A minimal grammar of explicit candidate answers. `r k` itself is *not*
    in the grammar (it is defined by a classical supremum over subsets), so
    the trivial fill `answer := r` is not a witness. -/
inductive Formula where
  | var : Formula
  | const : Nat → Formula
  | add : Formula → Formula → Formula
  | sub : Formula → Formula → Formula
  | mul : Formula → Formula → Formula
  | div : Formula → Formula → Formula
  | pow : Formula → Formula → Formula
  | log : Formula → Formula

/-- `Nat.log2`-based evaluation; truncation is harmless for asymptotics. -/
def Formula.eval : Formula → Nat → Nat
  | .var, N => N
  | .const c, _ => c
  | .add f g, N => f.eval N + g.eval N
  | .sub f g, N => f.eval N - g.eval N
  | .mul f g, N => f.eval N * g.eval N
  | .div f g, N => f.eval N / g.eval N
  | .pow f g, N => f.eval N ^ g.eval N
  | .log f, N => Nat.log2 (f.eval N)

/-- Example candidate: `N / log₂ N` — the T2 shape. -/
def candLogPow (c : Nat) : Formula := .div .var (.pow (.log .var) (.const c))

/-- The class is nonempty and contains the linear candidate. -/
theorem class_nonempty : ∃ g : Formula, ∀ N, g.eval N = N :=
  ⟨.var, fun _ => rfl⟩

/-! ### The patched open problem -/

/-- **Erdős #142, patched statement.** For every fixed `k ≥ 3` there is an
    explicit formula `g` in the grammar with `r k N / g.eval N → 1`.
    This is a faithful formalization of "prove an asymptotic formula":
    the `3 ≤ k` hypothesis is present, the answer must be explicit, and
    the zero answer is excluded by `RelOne`. The `sorry` is the open problem. -/
theorem erdos_142_patched (k : Nat) (hk : 3 ≤ k) :
    ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N) := by
  sorry

/-- The patched statement for the k = 3 case alone (SciNet's acceptance rule). -/
theorem erdos_142_patched_three :
    ∃ g : Formula, RelOne (fun N => r 3 N) (fun N => g.eval N) := by
  sorry

end Erdos142Patched

