import IntervalLaws

/-!
# The Szekeres–Erdős–Turán base-3 construction, for every `n`

`szek n` lists the `2^n` numbers below `3^n` whose base-3 digits are all `0` or `1`.
The largest of them is `(3^n - 1)/2`, so they lie in `[0, (3^n + 1)/2)`. If `x + z = 2y`
for three such numbers, comparing the last digit (no carries occur) gives equal last
digits, and induction gives `x = z`. Hence the set has no three-term progression.

Consequences (all `n`, no computation):
* `szek_admissible n : IntervalAdmissible 3 ((3^n + 1)/2) (szek n)`;
* `szek_lower n : 2^n ≤ r 3 ((3^n + 1)/2)`.

In the OEIS indexing (subsets of `{1,…,M}`) this is `A003002((3^n+1)/2) ≥ 2^n`. It is the
classical lower bound of Erdős and Turán (1936), attributed to Szekeres; it gives
`r_3(N) ≫ N^{log 2/log 3}` and is far weaker than Behrend's bound. It is formalized here
as a general theorem, not a finite check.
-/

namespace Erdos142Patched
namespace Szekeres

/-- Numbers below `3^n` with base-3 digits in `{0,1}`. -/
def szek : Nat → List Nat
  | 0 => [0]
  | n + 1 => (szek n).map (3 * ·) ++ (szek n).map (3 * · + 1)

theorem mem_succ {n x : Nat} :
    x ∈ szek (n + 1) ↔ ∃ y ∈ szek n, x = 3 * y ∨ x = 3 * y + 1 := by
  simp only [szek, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨y, hy, Or.inl rfl⟩
    · exact ⟨y, hy, Or.inr rfl⟩
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩

theorem length_szek (n : Nat) : (szek n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [szek, ih, Nat.pow_succ]; omega

/-- Every member is at most `(3^n - 1)/2`. -/
theorem bound {n x : Nat} (hx : x ∈ szek n) : 2 * x + 1 ≤ 3 ^ n := by
  induction n generalizing x with
  | zero => simp [szek] at hx; subst hx; decide
  | succ n ih =>
    obtain ⟨y, hy, hxy⟩ := mem_succ.mp hx
    have := ih hy
    rw [Nat.pow_succ]
    rcases hxy with rfl | rfl <;> omega

/-- The digit argument: `x + z = 2y` forces `x = z`. -/
theorem no_midpoint {n x y z : Nat} (hx : x ∈ szek n) (hy : y ∈ szek n) (hz : z ∈ szek n)
    (h : x + z = 2 * y) : x = z := by
  induction n generalizing x y z with
  | zero => simp [szek] at hx hz; omega
  | succ n ih =>
    obtain ⟨x', hx', hxe⟩ := mem_succ.mp hx
    obtain ⟨y', hy', hye⟩ := mem_succ.mp hy
    obtain ⟨z', hz', hze⟩ := mem_succ.mp hz
    -- last digits agree and the quotients satisfy the same relation
    have hq : x' + z' = 2 * y' := by
      rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl <;> rcases hze with rfl | rfl <;> omega
    have := ih hx' hy' hz' hq
    subst this
    rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl <;> rcases hze with rfl | rfl <;> omega

theorem nodup_szek (n : Nat) : (szek n).Nodup := by
  induction n with
  | zero => simp [szek]
  | succ n ih =>
    have map_nodup : ∀ (f : Nat → Nat), (∀ a b, f a = f b → a = b) →
        ∀ l : List Nat, l.Nodup → (l.map f).Nodup := by
      intro f hf l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, iht hl.2⟩
        intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        exact hl.1 (hf b a hfb ▸ hb)
    rw [szek, List.nodup_append]
    refine ⟨map_nodup _ (fun a b h => by omega) _ ih,
      map_nodup _ (fun a b h => by omega) _ ih, ?_⟩
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    omega

/-- The construction is an admissible three-term set in `[0, (3^n + 1)/2)`. -/
theorem szek_admissible (n : Nat) : IntervalAdmissible 3 ((3 ^ n + 1) / 2) (szek n) := by
  refine ⟨nodup_szek n, fun x hx => ?_, ?_⟩
  · have := bound hx; omega
  · intro a d hd hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    have := no_midpoint h0 h1 h2 (by omega)
    omega

/-- **Szekeres lower bound, every `n`:** `r_3((3^n+1)/2) ≥ 2^n`. -/
theorem szek_lower (n : Nat) : 2 ^ n ≤ r 3 ((3 ^ n + 1) / 2) := by
  have := interval_length_le_r 3 _ _ (szek_admissible n)
  rwa [length_szek] at this

/-- For `n ≤ 5` the bound equals OEIS A003002 at `M = (3^n+1)/2 = 1, 2, 5, 14, 41, 122`
(values `1, 2, 4, 8, 16, 32`); the vendored b-file stops at `M = 226`, so larger `n` are
not compared here. Lean proves only the inequality `szek_lower`. This instance is a kernel
check of the witness size at `n = 3`. -/
theorem szek_three : (szek 3).length = 8 ∧ (3 ^ 3 + 1) / 2 = 14 := by decide

#print axioms szek_admissible
#print axioms szek_lower

end Szekeres
end Erdos142Patched
