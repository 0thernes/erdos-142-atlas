# STATEMENT_FIDELITY: tower → r₃(N) transfer (Behrend / Green–Wolf / potential windows)

Modules: `BehrendDigitTransfer.lean`, `GreenWolfFiniteTransfer.lean`,
`PotentialWindowTransfer.lean`, `BehrendTransferHypotheses.lean`,
`ProductPotentialTransfer.lean`; audit:
`VerifyBehrendTransferAxioms.lean`. Zero-Mathlib, Lean `leanprover/lean4:v4.35.0`.
No `sorry`, `admit`, `native_decide`, or new axioms. Every headline theorem reports
`[propext, Classical.choice, Quot.sound]`.

`r 3 N` is the atlas's exact extremal function `Erdos142Patched.r 3 N`: the largest
duplicate-free list in `[0, N)` with no 3-term AP of positive common difference.

## References
- F. A. Behrend, *On sets of integers which contain no three terms in arithmetical
  progression*, Proc. Nat. Acad. Sci. USA 32 (1946), 331–332.
- C. Elsholtz, Z. Hunter, L. Proske, L. Sauermann, *Improving Behrend's construction:
  sets without arithmetic progressions in integers and over finite fields*,
  arXiv:2406.12290 (2024). See Prop. 2.1 and the end of Section 3.
- C. Elsholtz, A. Roth, *A tower of reducible sets and new lower bounds for three-term
  progression-free sets in F_p^n and in the integers*, arXiv:2611.40206v1 (2026).
  See Prop. 6.2 (transfer) and Thm. 1.2 (C′ < 2.17035).

## Proved statements (kernel-checked)

| Lean name | Statement (informal, faithful to the Lean) | Source step |
|---|---|---|
| `BehrendDigitTransfer.enc_mid_of_eq` | Digits `< m`, equal lengths: `enc(x)+enc(z) = 2 enc(y)` in base `2m−1` ⇒ coordinatewise `x_i+z_i = 2y_i` (no carries) | Behrend 1946 |
| `BehrendDigitTransfer.digit_transfer` | A duplicate-free, coordinatewise-3-AP-free family of length-`n` digit vectors `< m` maps by `enc` to an admissible 3-AP-free subset of `[0,(2m−1)^n)` | Behrend 1946 |
| `BehrendDigitTransfer.potential_digit_transfer` | With an integer potential `h ≤ K` strictly convex along exact midpoints: `|S| ≤ (K+1) · r 3 ((2m−1)^n)` | EHPS Prop. 2.1 (exact, no wrap) |
| `BehrendDigitTransfer.behrend_explicit_N` | `1 ≤ m`, `(2m−1)^n ≤ N` ⇒ `m^n ≤ (n(m−1)² + 1) · r 3 N` | Behrend 1946, exact finite form |
| `GreenWolfFiniteTransfer.green_wolf_finite_transfer` | `q` prime, `N < q`, `S ⊆ (ℤ/qℤ)^n` duplicate-free and `D`-robust (every mod-`q` 3-AP in `S` has `z−x` in the centred box `(−D,D)^n`), `N · #box < q^n` ⇒ `N·|S| ≤ q^n · r 3 N` | Green–Wolf dilation, ER Prop. 6.2 ¶2 |
| `GreenWolfFiniteTransfer.box_count_le` | `#{v ∈ (ℤ/qℤ)^n : v ∈ (−D,D)^n} ≤ (2D−1)^n` for `D ≥ 1` | counting |
| `GreenWolfFiniteTransfer.green_wolf_finite_transfer_explicit` | Same, with hypothesis `N(2D−1)^n < q^n` | — |
| `GreenWolfFiniteTransfer.green_wolf_nonvacuous` | Instance `q=5,n=1,N=2,D=1`: `2 ≤ 5 · r 3 2` | NonVacuity |
| `PotentialWindowTransfer.potential_window_robust` | Integer potential `h ≤ K` with `2h(y) + dsq(x,z) ≤ h(x)+h(z)+s` along mod-`q` 3-APs, `2W+s ≤ D²` ⇒ some window `{h/W = j}` keeps `≥ |S|/(K/W+1)` points and is `D`-robust | ER Prop. 6.2 ¶1 (windows of width δ²/2) |
| `PotentialWindowTransfer.potential_green_wolf_transfer` | ⇒ `N·|S| ≤ (K/W+1) · (q^n · r 3 N)` | ER Prop. 6.2, finite form |
| `BehrendTransferHypotheses.tower_transfer_conditional` | **Conditional on `GridPotentialFamily L K s`**: `N · L q n ≤ (K q n / W + 1)·(q^n · r 3 N)` | ER Prop. 6.2, finite form |
| `BehrendTransferHypotheses.behrend_grid_family` | `GridPotentialFamily` holds unconditionally for the Behrend box family: `m=(q+1)/2`, `L = m^n`, `K = 2n(m−1)²`, `s = 0` | NonVacuity |
| `BehrendTransferHypotheses.behrend_green_wolf_route` | Unconditional instance of the chain for the Behrend family | NonVacuity |
| `ProductPotentialTransfer.product_potential` | `S ⊆ (ℤ/qℤ)^d` duplicate-free with discrete potential (slack `s`, bound `K`) ⇒ `S^k ⊆ (ℤ/qℤ)^{kd}` duplicate-free, `|S^k| = |S|^k`, summed potential with slack `k s`, bound `k K` | ER Prop. 6.2 ¶1 (k-fold product) |
| `ProductPotentialTransfer.block_transfer_conditional` | **Conditional on `BlockPotentialFamily d L K s`** (one fixed block dimension `d`): `2W + k s ≤ D²`, `N(2D−1)^{kd} < q^{kd}`, `q` prime `> N` ⇒ `N·(L q)^k ≤ (k K(q)/W + 1)·(q^{kd}·r 3 N)` | ER Prop. 6.2, finite form |
| `ProductPotentialTransfer.behrend_block_family` | `BlockPotentialFamily 1` holds for the 1-dimensional Behrend digit block | NonVacuity |
| `RationalPotentialDiscretization.cong_gridPt` | Grid vectors `x,y,z ∈ [0,q)^n` with `x + z ≡ 2y (mod q)` coordinatewise ⇒ `Cong3AP (x/q) (y/q) (z/q)` | discretization |
| `RationalPotentialDiscretization.dsq_cast` | `dsq x z = q² · normSq (x/q) (z/q)` exactly (in `ℚ`) | discretization |
| `RationalPotentialDiscretization.rational_potential_discretizes` | **(H-disc, general.)** `HasPotential d R M f`, `q ≥ 1`, `S` grid vectors with `v/q ∈ R` ⇒ `HasDiscretePotential q 1 ⌊q²M⌋ S (v ↦ ⌊q² f(v/q)⌋)` | ER Prop. 6.2 (rounding `h ≈ q² f(v/q)`) |
| `RationalPotentialDiscretization.rational_potential_block_family` | `HasPotential d R M f` + explicit lattice lists with `L q ≤ |S|`, `v/q ∈ R` (every prime `q`) ⇒ `BlockPotentialFamily d L (q ↦ ⌊q²M⌋) 1` | — |
| `RationalPotentialDiscretization.rational_potential_transfer` | Same hypotheses, `q` prime `> N`, `2W + k ≤ D²`, `N(2D−1)^{kd} < q^{kd}` ⇒ `N·(L q)^k ≤ (k⌊q²M⌋/W + 1)·(q^{kd}·r 3 N)` | ER Prop. 6.2, finite form |
| `RationalPotentialDiscretization.f1_potential` | `HasPotential 1 F1Set (1/8) (u ↦ 2⟨u⟩²)` for the tower's base species `F_1 = {u ∈ [0,1) : ⟨u⟩ < 1/4}` | ER §6 base case |
| `RationalPotentialDiscretization.f1_block_family` | `BlockPotentialFamily 1 (q ↦ 2⌊q/4⌋) (q ↦ ⌊q²/8⌋) 1`, unconditional (`vol F_1 = 1/2`, count error `≤ 2`) | — |
| `RationalPotentialDiscretization.f1_floor_transfer` | Unconditional: `q` prime `> N`, `1 ≤ D`, `1 ≤ W`, `2W + k ≤ D²`, `N(2D−1)^k < q^k` ⇒ `N·(2⌊q/4⌋)^k ≤ (k⌊q²/8⌋/W + 1)·(q^k·r 3 N)` | Behrend-type (density 1/2) |
| `RationalPotentialDiscretization.f1_floor_transfer_nonvacuous` | Instance `q=7,k=1,N=2,D=2,W=1` | NonVacuity |
| `RationalPotentialDiscretization.discretize_nonvacuous` | `rational_potential_discretizes` applied to `F_1` at `q = 8`, `|S| = 4` | NonVacuity |
| `RationalPotentialDiscretization.r3_100000_ge_7` | Unconditional: `7 ≤ r 3 100000` (`f1_floor_transfer` at `q = 100003` (prime by trial division, `prime_100003`), `k = 5`, `D = 5000`, `W = 12499997`). Far weaker than elementary bounds; a concrete instance only, not evidence for `C′ < 2.15549` | NonVacuity |
| `ThinnedTowerPotential.ethin_pot_ineq` | On `E_th = E(2/5) ∩ {s < 1/4 ⇒ ⟨u⟩ ≤ 1/5} ∩ {s ≥ 1/4 ⇒ s ≥ 3/10}`: `x, y, z ∈ E_th`, `Cong3AP x y z` ⇒ `2 f(y) + ‖x−z‖² ≤ f(x) + f(z)` for the explicit piecewise rational `f = ethinPot` (`s < 1/4`: `2⟨u⟩² + 2s² − ⟨u⟩/3 − 287s/20 + 321/80`; `s ≥ 1/4`: `2u² + 2s² − u − 101s/60 + 127/240`) | ER §6 (H-base, thinned 2-dim block) |
| `ThinnedTowerPotential.ethin_potential` | **(H-base for the thinned base block, unconditional.)** `HasPotential 2 EThin 5 ethinPot` | ER §6 |
| `ThinnedTowerPotential.ethin_isBlock` | `IsBlock 1 EThin` (sub-block of `EBlock_isBlock` at `γ = 2/5`) | ER Def. 3.1 |
| `ThinnedTowerPotential.thinGrid_in` | Explicit lattice list `thinGrid q` (three rectangles, one per piece of `E_th`, empty for `q ≤ 40`): every `v ∈ thinGrid q` has `v/q ∈ E_th`; `thinGrid_nodup`, `thinGrid_grid`, `thinGrid_length : |thinGrid q| = thinL q = ⌊q/10⌋⌊q/4⌋ + ⌊q/20⌋⌊q/4⌋ + ⌊q/8⌋⌊q/3⌋` (`q > 40`) | H-count (weak) |
| `ThinnedTowerPotential.ethin_block_family` | `BlockPotentialFamily 2 thinL (q ↦ ⌊5q²⌋) 1`, unconditional | — |
| `ThinnedTowerPotential.ethin_floor_transfer` | Unconditional: `q` prime `> N`, `1 ≤ D`, `1 ≤ W`, `2W + k ≤ D²`, `N(2D−1)^{2k} < q^{2k}` ⇒ `N·(thinL q)^k ≤ (k(5q²)/W + 1)·(q^{2k}·r 3 N)` | ER Prop. 6.2, finite form |
| `ThinnedTowerPotential.prime_10000000019` | `10000000019` is prime (binary-split kernel trial division up to `100000`, `decide`, no `native_decide`) | — |
| `ThinnedTowerPotential.r3_ten_pow_ten_ge_20` | Unconditional: `20 ≤ r 3 (10^10)` (`q = 10000000019`, `k = 3`, `D = 107721735`, `W = 5801986095705111`). Far weaker than elementary bounds (base-3 digit sets give about `2·10^6`); a concrete instance of the `d = 2` chain only, not evidence for `C′ < 2.15549` and not a Behrend-type `2.355` bound | NonVacuity |
| `ThinnedTowerPotential.ethin_nonvacuous` | At `q = 41`: `|thinGrid 41| = 125`, `[0,0]/41 ∈ E_th`, and the potential inequality is instantiated | NonVacuity |

## Stated hypotheses (NOT proved; never assumed as axioms)

1. **(H-count / H-disc / H-base).** Status after `RationalPotentialDiscretization.lean` and `ThinnedTowerPotential.lean`:
   - **H-disc is discharged in general** (`rational_potential_discretizes`): any set with a
     rational potential `HasPotential d R M f` yields an integer grid potential with slack
     `1` and bound `K q = ⌊q² M⌋`, for every `q`. No assumption on `d` or on the shape of `R`.
   - **d = 1 is fully unconditional** (`f1_block_family`): the base species `F_1` gives
     `BlockPotentialFamily 1 (q ↦ 2⌊q/4⌋) (q ↦ ⌊q²/8⌋) 1`. Its density is `1/2`, the
     Behrend density, so this recovers only a Behrend-type exponent (`2√(2 ln 2) ≈ 2.355`).
     It is not evidence for `C′ < 2.15549`.
   - **H-base for the thinned 2-dimensional base block is discharged**
     (`ThinnedTowerPotential.ethin_potential`): `HasPotential 2 EThin 5 ethinPot` with thinning
     `g = 1/20` (high zone `s ≥ 3/10`) and `η = 1/20` (low zone `⟨u⟩ ≤ 1/5`), and
     `IsBlock 1 EThin`. The parameters came from a continuum cutting-plane LP
     (scratch scripts outside the repo, not part of the proof); the inequality itself is kernel-checked over
     all 27 zone triples × 9 wrap patterns.
   - **Still open, CONDITIONAL (H-base, higher floors):** potentials on the thinned tower floors
     of dimension `> 2` built on `E_th`. `multispecies_potential_step` /
     `tilted_potential_preservation` take `HasPotential` on the previous floors as premises; no
     thinned tower over `E_th` is defined or proved yet.
   - **Unthinned obstruction (FS67, proof-checked, standalone Mathlib).** The earlier grid LPs
     for `E(2/5)` reported optimal `max h / q²` near 2.7, 5.4, 7.5, 10.2 for `q = 15, 31, 45, 61`.
     [FourSite.noE](../lab/remark67/FourSite.lean) rules out every real-valued pointwise potential
     on the exact `E(γ)` for `1/4 ≤ γ ≤ 1/2`. The same file treats both families in ER Remark 6.7.
     [Seam.firstFloor](../lab/remark67/Seam.lean) forces loss at least `1/(2048(6M+1))` for
     oscillation at most `M`, even using only distinct endpoints. For `M ≥ 9/4`,
     [Hinge.achieves](../lab/remark67/Hinge.lean) gives loss at most `1/(8(M−5/4))` for the full law.
     See the [quantitative proof](../lab/remark67/Seam.tex) for the precise scope.
   - **H-count, d = 2, weak form proved:** `thinGrid` gives `thinL q ≈ 0.079 q²` points, while
     `vol E_th = 203/800 = 0.25375`. **Still open, CONDITIONAL (H-count, sharp):** lattice lists
     with `L q ≥ q^d · vol(T_d) − O(q^{d−1})`, and `vol` of the thinned floors tending to the
     unthinned volume as `g, η → 0`.
   - **Honest comparison.** The proved `d = 2` instance `20 ≤ r 3 (10^10)` is far below trivial
     bounds. Even with sharp counts and H-asymp, the fixed block `E_th` alone would give
     `C′ = 2√(ln(1/vol E_th)) = 2√(ln(800/203)) ≈ 2.342` (arithmetic, not kernel-checked): just
     below Behrend's `2.355`, far from `2.15549`. The volume-only figure `≈ 2.221` for unthinned `E(2/5)`
     cannot be obtained by a pointwise potential on that exact block.
     Reaching `2.15549` needs the full tower (H-base on all floors, H-spec, H-asymp).
   Once some fixed `d` has both a `HasPotential` and such lists,
   `rational_potential_block_family` gives `BlockPotentialFamily d L (q ↦ ⌊q²M⌋) 1` and
   `rational_potential_transfer` gives the finite inequality, with no further rounding work.
2. **(H-spec).** The spectral enclosure certified in `MultiSpeciesReducibleTower`
   implies `vol(T_d)^(1/d) → r_∞ ≥ 0.559472`. Not formalized.
3. **(H-asymp).** Choosing `D ≈ q N^(−1/n)/2`, `W ≈ D²/2`, `K ≈ c n q²` gives
   `r 3 N ≳ N ρ^n N^(−2/n) / (c′ n)`, and `n ≈ √(2 ln N / ln(1/ρ))` gives
   `r_3(N) ≥ N exp(−(2√(ln ρ^(−2)) + o(1)) √(ln N))`. This optimization is not
   formalized.

`multispecies_behrend_nat_lt_2_15549` is constant arithmetic only: it certifies
`2√(ln r^(−2)) < 2.15549` at `r = 0.559472`. Combined with hypotheses 1–3 it would give
`C′ < 2.15549`. Without them it is **not** a lower bound for `r_3(N)`.

## Erratum check
The formula `C′ = 2√(ln r^(−2))` matches Elsholtz–Roth Prop. 6.2
(`C_R = 2√((2/d) log₂(1/vol R))` in base 2, times `√ln 2`): `r = 0.554993` gives
2.170345 (their 2.17035), `r = 0.559323` gives 2.155974, `r = 0.559472` gives 2.155480.
No erratum was found in the transfer arithmetic. The open part is hypotheses 1–3, not the
constant.
