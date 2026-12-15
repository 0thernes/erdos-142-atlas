# Statement Fidelity Audit (`erdos-142-planar-notch-obstruction`)

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`, Independent Researcher, Spokane, Washington)  
**Toolchain:** `leanprover/lean4:v4.37.0-rc1` + Mathlib `c47f9ad906c5ec32a953f99911b446cd26dcc123`  
**Compiler Guards:** `autoImplicit = false`, `relaxedAutoImplicit = false`  
**Status:** Not externally peer-reviewed; Erdős Problem #142 remains **OPEN**.

## 1. Palomar Surface Isolation

- `PalomarChallenge.lean` imports only `Mathlib.MeasureTheory.Measure.Lebesgue.Basic` and declares all 11 definitions and 4 challenge theorems in namespace `PlanarNotch.Palomar` (with deliberate `by sorry` only in the four theorem bodies; zero `sorry` in definitions).
- `PalomarSolution.lean` does **not** import `PalomarChallenge.lean`. Shared definitions live in `PlanarNotch/Defs.lean`, so `PalomarSolution`'s entire transitive import closure contains zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
- Every theorem and definition name in `comparator.json` matches character-for-character and type-for-type between `PalomarChallenge.lean` and `PalomarSolution.lean`.

## 2. Mathematical Fidelity of Every Definition

| Paper Object | Lean Declaration (`PlanarNotch.Palomar.*`) | Fidelity Check |
|---|---|---|
| Planar representative coordinate $(s,t) \in \mathbb{R}^2$ | `Pt := ℝ × ℝ` | Exact real plane (no finite-grid discretization shortcut). |
| Elsholtz–Roth notch boundary $G_\beta(\tau) = \frac{(\beta-\tau)(1-8\tau)}{1+8\tau}$ | `G (β τ : ℝ) : ℝ` | Literal algebraic formula; denominator $1+8\tau > 0$ holds throughout $\tau \ge 0$ (no division-by-zero junk values). |
| Low strip $L_\beta$, high strip $H_\beta$, planar notch $N_\beta$, domain $R_\beta$ | `inL`, `inH`, `inN`, `R` | Literal definitions of the half-periodic low strip ($\sigma = s \bmod \tfrac{1}{2}$), high strip, and curved planar notch; `R β = L_β ∪ H_β ∪ N_β`. |
| Midpoint-potential law (1) modulo $\mathbb{Z}^2$ | `MidpointLaw S f` | For all $x,y,z \in S$ and $i,j \in \mathbb{Z}$ with $x + z = 2y + (i,j)$, $2 f(y) + \|x - z\|_2^2 \le f(x) + f(z)$, including repeated endpoints ($x=z$). |
| Oscillation bound $\sup_S f - \inf_S f \le K$ | `OscBounded S f K` | Direct pairwise inequality $\forall x,y \in S,\; f(x) - f(y) \le K$; requires **no** measurability or continuity assumption on $f$. |
| Uniform high-gap + reduced-notch retained domain | `UniformRetained β g lam` | Keeps $L_\beta$, shifts the bottom of $H_\beta$ to $t \ge \tfrac{1}{4} + g$, and scales notch width to $s < \lambda G_\beta(t - \tfrac{1}{2})$. |
| Translation triangle $U_\eta$ | `TransTri η` | $\{(p,q) \in \mathbb{R}^2 : 0 \le q \le p \le \eta/1024\}$; exact 2D Lebesgue measure `volume (TransTri η) = ENNReal.ofReal (η^2 / (2 * 1024^2))` proved from Mathlib's `MeasureTheory.volume` in `PlanarNotch/MeasureBridge.lean`. |
| Stage count $n(\beta,\eta)$ | `chainLen β η` | $\lfloor (12\beta - 1) / (800\eta) \rfloor$; strictly $\ge 6$ whenever $\eta \le (12\beta - 1)/5120$, and $\ge 10$ at $\beta = 1/8, L_0 = 14$ (proved in `NonVacuity.lean`). |

## 3. Non-Vacuity & Negative Controls

- `NonVacuity.lean` instantiates the main theorems at both $\beta = 1/10$ (recovering and formalizing the single-parameter note `NotchReview142`) and the exact upper endpoint $\beta = 1/8$, proving `chainLen (1/8) (2^(-14)) ≥ 10` (forcing $K \ge (2^{10}-1)/36 = 341/12 > 28.416$).
- `Theorem 4` uses Mathlib's outer-measure subadditivity (`measure_biUnion_finset_le`) and translation invariance (`volume.IsAddLeftInvariant`), so it requires **zero** measurability assumption on the retained set $S$ or the deleted set $R_\beta \setminus S$!
- Three negative controls in `Falsify/` (`BadBetaAtTwelfth.lean`, `BadBetaAboveEighth.lean`, `BadBound.lean`) are verified to fail Lean 4 elaboration.

## 4. Honest Boundary of Claims

- Theorems 1–4 rule out bounded real-valued midpoint potentials (and force exponential oscillation blow-up $K \ge \exp(\Omega_\beta(\delta^{-1/2}))$ under arbitrary deletions of outer measure $\delta$) on the planar notched domain $R_\beta$ for all $\beta \in (1/12, 1/8]$.
- They do **not** resolve Erdős Problem #142 or imply a direct asymptotic improvement to Kelley–Meka / Bloom–Sisask / Elsholtz–Roth density bounds; rather, they establish a rigorous structural obstruction to extending quadratic-potential / midpoint-convexity barrier methods across the entire Elsholtz–Roth planar notch regime $\beta \in (1/12, 1/8]$.
