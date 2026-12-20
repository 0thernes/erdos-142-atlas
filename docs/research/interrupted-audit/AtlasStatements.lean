/-
SPDX-License-Identifier: Apache-2.0
Independent statement checks for the interval results. Use check_statements.py
after the ordinary build and check_full_ci.py in the pinned environment.
-/
import RawCount
import FullLimit

set_option autoImplicit false
open Filter Topology FV142B Finset CountDoubling GrokU
namespace AtlasStatements

-- Pin the endpoints, the raw count, the objective and the domain of lifts.
example (k n : ℕ) : maxCard k n =
    sSup {Finset.card s | (s) (_ : s ⊆ Icc 1 n) (_ : IsAPOfLengthFree (s : Set ℕ) k)} := rfl

example (n : ℕ) : UFull n =
    sSup {t | ∃ y, feasibleFull n y ∧ (∑ i ∈ range n, y {i}) = t} := rfl

example (n : ℕ) (y : Moment) : feasibleFull n y ↔
    y ∅ = 1 ∧
    (∀ s : Finset ℕ, 3 < s.card → y s = 0) ∧
    (∀ s : Finset ℕ, ¬ s ⊆ range n → y s = 0) ∧
    (∀ a b c, Is3AP a b c → c < n → y {a,b,c} = 0) ∧
    (∀ i, i < n → 0 ≤ y {i} ∧ y {i} ≤ 1) ∧
    (∀ a b c, a < b → b < c → c < n → ∀ neg ⊆ ({a,b,c} : Finset ℕ),
      0 ≤ atomVal y {a,b,c} neg) ∧
    (∀ a b c, Is3AP a b c → c < n → 0 ≤ (2 : ℝ) - y {a} - y {b} - y {c}) ∧
    (∀ a b c, Is3AP a b c → c < n → ∀ u v, u < v → v < n →
      ∀ kind ≤ 3, 0 ≤ ap2Val y a b c u v kind) := Iff.rfl

theorem existsExtremal : ∃ r, Extremal r := CountDoubling.existsExtremal

theorem digit {n m : ℕ} : Pack n m → Pack (3*n) (2*m) := CountDoubling.lift

theorem growth {r : ℕ → ℕ} : Extremal r → ∀ n, 2*r n ≤ r (4*n) :=
  CountDoubling.quadruple

theorem squared {r : ℕ → ℕ} : Extremal r → ∀ n,
    2*r n * r n ≤ r (2*n) * r (2*n) ∨
    2*r (2*n) * r (2*n) ≤ r (4*n) * r (4*n) := CountDoubling.obstruction

theorem frequent {r : ℕ → ℕ} : Extremal r → ∀ N,
    ∃ n, N ≤ n ∧ 0 < n ∧ 7*r n ≤ 5*r (2*n) := CountDoubling.frequent

theorem packing (n m : ℕ) :
    (∃ g : ℕ → ℕ, (∀ i, i < m → g i < n) ∧
      ∀ i j k, i < m → j < m → k < m → g i + g k = 2*g j → i = j ∧ j = k) ↔
    ∃ s : Finset ℕ, s ⊆ Icc 1 n ∧ IsAPOfLengthFree (s : Set ℕ) (3 : ℕ∞) ∧ s.card = m :=
  CountDoubling.pack_iff n m

theorem canonical : Extremal (maxCard 3) := CountDoubling.canonical

theorem fourfold (n : ℕ) : 2 * maxCard 3 n ≤ maxCard 3 (4*n) := by
  fail_if_success exact True.intro
  exact CountDoubling.fourfold n

theorem interpolation (f : ℝ → ℝ) :
    (∀ᶠ n : ℕ in atTop, (maxCard 3 n : ℝ) = f (n:ℝ)) →
    ¬ Tendsto (fun x : ℝ => f (2*x) / f x) atTop (𝓝 (1:ℝ)) :=
  CountDoubling.no_interpolation f

theorem raw : ¬ (∀ k : ℕ, 3 ≤ k → ∃ f : ℝ → ℝ,
    (∀ᶠ n : ℕ in atTop, (maxCard k n : ℝ) = f (n:ℝ)) ∧
    Tendsto (fun x : ℝ => f (2*x) / f x) atTop (𝓝 (1:ℝ))) :=
  CountDoubling.refute_raw

theorem witness (n : ℕ) : feasibleFull n (FullLimit.sixMoment n) :=
  FullLimit.feasible_six n

theorem lower (n : ℕ) : n * (6/13 : ℝ) ≤ UFull n := FullLimit.lower n

theorem finite {n l : ℕ} : 3 ≤ n → 0 < l →
    l * (39 * UFull n - 18 * n) ≤ 12 * (n:ℝ) + 2700 / 29 * (((41:ℝ)/6)^l - 2^l) :=
  FullLimit.finite_bound

theorem limit : UFull_lim = (6:ℝ)/13 := FullLimit.exact_limit

theorem convergence : Tendsto (fun n : ℕ => UFull n / n) atTop (𝓝 ((6:ℝ)/13)) :=
  FullLimit.tends

theorem infimum : sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = UFull n / n} = (6:ℝ)/13 := by
  fail_if_success have wrongIndex : sInf {r : ℝ | ∃ n : ℕ, r = UFull n / n} = (6:ℝ)/13 :=
    FullLimit.positive_infimum
  fail_if_success have wrongModel : sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = U n / n} = (6:ℝ)/13 :=
    FullLimit.positive_infimum
  exact FullLimit.positive_infimum

end AtlasStatements

#print axioms AtlasStatements.existsExtremal
#print axioms AtlasStatements.digit
#print axioms AtlasStatements.growth
#print axioms AtlasStatements.squared
#print axioms AtlasStatements.frequent
#print axioms AtlasStatements.packing
#print axioms AtlasStatements.canonical
#print axioms AtlasStatements.fourfold
#print axioms AtlasStatements.interpolation
#print axioms AtlasStatements.raw
#print axioms AtlasStatements.witness
#print axioms AtlasStatements.lower
#print axioms AtlasStatements.finite
#print axioms AtlasStatements.limit
#print axioms AtlasStatements.convergence
#print axioms AtlasStatements.infimum
