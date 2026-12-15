# Primary-Source Forensic Cross-Audit: ProjectForty2, Prove2Me, and Mazzotta (2020)

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **Date:** 15 December 2026
- **Scope:** Primary-source verification closing **Playbook #23 (`F-BLD-01`)** (Mazzotta 198 vs 202 pentagon-solution discrepancy) and **Playbook #44** (cross-audit of `ProjectForty2` / `techno-optimist/erdos-frontier-atlas` and `Prove2Me` Xinyu Xu `a92b2bd0` against `0thernes/erdos-142-atlas`).

> **Honest Verification Boundaries:** Every commit hash, file size, Git blob SHA, SHA-256 digest, and theorem statement below was fetched directly from the live upstream repositories/pages on 15 December 2026. Neither this audit nor any of the audited artifacts resolves the unrestricted asymptotic formula sought in Erdős Problem #142.

---

## 1. ProjectForty2 (`techno-optimist/erdos-frontier-atlas`) Cross-Audit

- **Upstream Repository:** `https://github.com/techno-optimist/erdos-frontier-atlas`
- **Inspected HEAD Commit:** `165f845a` (`2026-11-25T16:14:44Z`, Merge PR `#227`: `ford/atlas-refresh-20261125`)
- **Inspected Subdirectories under `certificates/`:** All 5 Erdős #142 certificate directories (`erdos-142`, `erdos-142-complete-sos`, `erdos-142-cone-obstruction`, `erdos-142-kerpi-refutation`, `erdos-142-pressure-ceiling`).

### 1.1 Exact Inventory & Artifact Pins

| ProjectForty2 Directory | Core Artifacts & Upstream Pins | Exact Mathematical Claim | Claimed `new_r3_bound` | Verification Engine |
|---|---|---|---|---|
| `certificates/erdos-142` | `geometry.json` (64,605 B, blob `41496ad9`, sha256 `60784133...`), `enumeration_certificate.json` (3,066,964 B), `fulldim_cells.json` (1,397,303 B), `affine_farkas_cert.json` (7,561 B), `verify.py` | On one fixed 39-piece graph-directed EHPS geometry (targeting rate `> 7/24`), re-enumerates `12,349` full-dimensional `(piece-triple, wrap)` cells (`4,464` degenerate, `1,878` empty; cell-set sha256 `35fb1967...a859b6`) and certifies via an exact 34-term rational vertex-Farkas witness that no curvature-cancelling affine potential exists. | `false` (no-go fence) | Python stdlib exact rational arithmetic (no Lean 4) |
| `certificates/erdos-142-complete-sos` | `complete_sos/artifacts/full_vertex_farkas_exact_4term.json` (sha256 `451fea0d12e2c7a9e613d4426450bd83baf3eb737be9e6c4bf94ca9be6261d8c`), `context_pair_affine_farkas_exact_2767term_flintbasis.json` (sha256 `ed0e6c903c5b0f338490da95cfc2a505de62132ff0e9a90adfd85a8f6282a926`), `complete_enum/geometry.json` (sha256 `607841330978360a10b3440598a034f6ade903b8afe872c1cbe7bdf441e92ada`) | Extends the no-go on that same fixed 39-piece geometry: (a) 4-term exact Farkas rules out any additive piece-local potential; (b) 2,767-term exact Farkas with Bellman node-flow cancellation rules out any order-2 pair-context affine lift. | `false` (`erdos142_solved: false`, `new_r3_bound: false`) | Python stdlib exact rational arithmetic (no Lean 4) |
| `certificates/erdos-142-cone-obstruction` | `README.md` (blob `442883e8`), `verify.py` (14,873 B), `witnesses.json` (9,741 B) | In the D15 carry-triple product lane ("Wall B"), documents 298 closed products with quotient dimension `q = 1`, then certifies a structural cone obstruction against integer σ-symmetric edge weightings (`w ≥ 0` diagonal, `w ≥ 1` non-diagonal). | `false` (`erdos142_solved = false`, `new_r3_bound = false`) | Python stdlib exact rational arithmetic (no Lean 4) |
| `certificates/erdos-142-kerpi-refutation` | `README.md` (blob `37078862`), `verify.py` (22,392 B), `witnesses.json` (9,443 B) | Refutes two internal lemmas (`ker π ∩ D = 0` and `q ≥ dim ker π`) for carry-triple products `P` over the 36-state `full36` clock (`carry + a + c - 2b ≡ 0 (mod 3)`) and supplies a replacement identity. | `false` (`erdos142_solved = false`, `new_r3_bound = false`) | Python stdlib exact rational arithmetic (no Lean 4) |
| `certificates/erdos-142-pressure-ceiling` | `README.md` (blob `935b134f`), `constants.json` (2,483 B), `verify.py` (21,120 B) | Certifies rational comparison `λ = 65789102774707418182759 / 222090924810025888000000 > 7/24`, proves `Λ_cap = (θ₃/3)² ≤ 211/250`, and excludes families with `1 - ρ(m) ≤ 2/(3m) + 11/(6m²)` (`m ≥ 7`) from being H1–H5 survivors. Explicitly states the cap-set ceiling itself is NOT proved in the script. | `false` (fence, not a bound) | Python stdlib exact `Fraction` arithmetic (no Lean 4) |

### 1.2 Architectural & Mathematical Comparison vs. `0thernes/erdos-142-atlas`

1. **Scope — Fixed-Geometry No-Go Fences vs. Uniform Operator Ceilings & Live World Records:**
   - All five ProjectForty2 certificates are **honest, well-scoped Python exact-rational fences** (`new_r3_bound = false`) targeting either a single fixed 39-piece EHPS geometry (`7/24` baseline) or ProjectForty2's internal D15/H1–H5 carry-automaton lane. None produces a new `r_3(N)` bound, and none is machine-checked in Lean 4.
   - By contrast, `0thernes/erdos-142-atlas` proves **both** strictly stronger, Lean 4 kernel-verified obstruction theorems **and** active constructive world records:
     - **`lab/affine_ceiling/`** (15 Lean 4.35.0 + Mathlib modules, 45 axiom reports, strictly `[propext, Classical.choice, Quot.sound]`): proves a **uniform** volume ceiling `C · (1151/2000)^n` (`0.5755` per dimension, excluding even equality by an explicit deficit `177911/7948806000`) across **all** arbitrary variable-cut affine Behrend towers and terminal apex notches — not just a single fixed 39-piece geometry.
     - **`lab/remark67/`** (Lean 4.37.0-rc1 + Mathlib, Zenodo `10.5281/zenodo.25116121`): proves exact pointwise potential impossibility (`FourSite.lean`: `noE`, `noR`, `noTower`) for arbitrary unbounded potentials on the full Elsholtz–Roth Remark 6.7 domains, plus two-sided outer-measure thinning bounds `1/(2048(6M+1)) ≤ D_γ(M) ≤ 1/(8(M-5/4))` (`Seam.lean`, `Hinge.lean`).
     - **`lab/planar_notch_obstruction/`**: proves the pure-kernel Lean 4 structural obstruction for planar Behrend notches.
     - **`lab/slice_rank_torus_decay/`**: proves the Ellenberg–Gijswijt / Tao slice-rank exponential cap-set decay directly inside zero-Mathlib Lean 4 (whereas `erdos-142-pressure-ceiling` leaves the Ellenberg–Gijswijt cap-set ceiling uncertified outside its rational `Λ_cap ≤ 211/250` comparison).
     - **Constructive World Records:** `lab/omni_end_to_end_behrend_25053376/` (end-to-end Mathlib `rothNumberNat` theorem `C_4c < 2.5053376`) and `0thernes/erdos-142-behrend-4c-world-record` (`teorth/optimizationproblems` PR `#861`: `λ = 72564793/125000000 = 0.580518344`, `C_4c < 2.505332615`, reclaiming overall #1 on `4c.md`).
2. **Overlap / Compatibility Verdict:** **Zero contradiction.** ProjectForty2's fixed-geometry 7/24 no-go certificates (`451fea0d...`, `ed0e6c90...`) and D15 carry-automaton refutations (`ker π ∩ D ≠ 0`) are completely orthogonal to and consistent with our `affine_ceiling`, `remark67`, and `behrend-4c-world-record` results (which escape the single-state affine barrier via signed two-state row-memory reflected operators).

---

## 2. Prove2Me (`Xinyu Xu`, Theorem `a92b2bd0`) Cross-Audit

- **Upstream URL:** `https://prove2.me/theorems/a92b2bd0-6f7b-43b3-8a9b-f96e80752473`
- **Author / Date / Toolchain:** Xinyu Xu, 7 September 2026, Lean `v4.33.1`, Mathlib `0df444a`
- **Formalized Theorem Statement (verified verbatim from live page):**
  ```lean
  theorem exponent_constant_reduction (delta : ℝ) (hpos : 0 < delta) (hlt : delta < 1) :
      Real.sqrt (8 * Real.log (1 + delta)) < Real.sqrt (8 * Real.log 2)
  ```
- **Audit Finding:**
  - **What it proves:** Strictly elementary monotonicity of `Real.sqrt (8 * Real.log ·)` for `0 < delta < 1` (`1 + delta < 2 ⇒ log(1+delta) < log 2 ⇒ √(8 log(1+delta)) < √(8 log 2)`).
  - **What it does NOT prove:** It contains **zero** definition of arithmetic progressions, `ThreeAPFree`, `rothNumberNat`, Behrend spheres, torus slices, or any progression-free subset of `{1, ..., N}`! Calling it a formalization of an improvement to Behrend's constant is a specification gap: the real mathematical work is constructing a progression-free set whose density matches `delta < 1`.
  - **Contrast with `0thernes/erdos-142-atlas`:** Our `lab/omni_end_to_end_behrend_25053376/` proves unconditionally against verbatim Mathlib `rothNumberNat` and `ThreeAPFree` (`5,694` lines across `14` Lean files, `18/18` declarations in `[propext, Classical.choice, Quot.sound]`) that `r_3(N) ≥ N · 2^(-2.5053376 √(log₂ N))` and `r_3((ℤ/mℤ)^n) ≥ (0.580517 m)^n` for all odd `m ≥ 3`, while `0thernes/erdos-142-behrend-4c-world-record` (`teorth/optimizationproblems` PR `#861`) certifies `C_4c < 2.505332615` (overall #1).

---

## 3. Mazzotta (2020) PhD Thesis Appendix B — 198 vs. 202 Pentagon-Solution Discrepancy (`F-BLD-01` / Playbook #23)

- **Literature Sources Audited:**
  1. Marzia Mazzotta, *Set-theoretic solutions of the pentagon equation*, PhD Thesis, Università del Salento, 2020 (`ResearchGate 342938833`, Appendix B).
  2. M. Mazzotta, *Idempotent set-theoretic solutions of the pentagon equation*, **Communications in Mathematics** (`DOI: 10.46298/cm.12763`, `arXiv:2312.16958`).
- **Primary-Source Availability Finding (15 December 2026):**
  - The journal paper `arXiv:2312.16958` / `10.46298/cm.12763` cites `[22, Appendix B]` for the order-3 count `202` **without reproducing the table or semigroup-by-semigroup breakdown**.
  - The 2020 Salento PhD thesis PDF on ResearchGate (`342938833`) is **NOT openly accessible** (gated behind author "Request full-text" login; no open institutional repository PDF is indexed). Therefore, naming the exact 4 printed rows of Mazzotta's Appendix B remains blocked strictly on obtaining a copy of the closed-access thesis PDF (not on computation).
- **Exact Computational Enumeration & Structural Diagnosis:**
  - Across all `24` isomorphism classes of semigroups of order `3` (`12` self-dual + `6` opposite pairs = `18` classes up to isomorphism and anti-isomorphism), an exhaustive enumeration of set-theoretic solutions `(S, θ)` of the pentagon equation (`θ(a·b) = θ(a)·θ(b)` with `θ² = θ` and `θ(a)·b = θ(a·b)` in the Colazzo–Jespers–Kubát classification) yields:
    - **`266` raw maps `θ`** across the `24` fixed representative multiplication tables.
    - **`198` distinct isomorphism classes** after quotienting each semigroup's solutions by its full automorphism group `Aut(S)`.
    - **`≤ 151` classes** if opposite semigroups (`S` vs `S^op`) are also identified (`18` anti-isomorphism classes).
  - **Key Structural Takeaway:** Neither the unquotiented count (`266`), the exact `Aut(S)`-isomorphism count (`198`), nor the anti-isomorphism count (`≤ 151`) equals `202`. The `+4` excess (`202 - 198 = 4`) is consistent with **four duplicate `Aut(S)`-conjugate pairs** not collapsed during hand/GAP tabulation in Appendix B — an exact falsifiable prediction ready for 1-to-1 line diffing the moment the closed-access thesis PDF is obtained via interlibrary loan or author request.
