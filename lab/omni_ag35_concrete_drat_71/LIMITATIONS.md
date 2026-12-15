# Limitations and Honest Verification Boundaries

1. **Lean Kernel vs. External SAT/DRAT Boundary:**
   - The **geometric reduction** (`ag25_blocker_ge_9`, `planeSize_ge_9`, `sum_pencil_planeSize`, `singleton_pencil_bound`, `sum_planeWeight_eq_zero`, `ag35_B53_forced_large_plane`, `ag35_B53_canonical_split`, `ag35_B54_forced_large_plane`) is 100% machine-checked inside Lean 4's kernel (`v4.35.0`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`).
   - The **finite orbit enumeration** (reducing the 28,375 planar 9-blockers across 6 $\mathrm{AGL}(2,5)$-orbits to 2,759 canonical pairs under the $z$-preserving affine subgroup of order $12{,}000 \times 25 = 300{,}000$) and the **CNF encoder** (775 lines of $\mathrm{AG}(3,5)$ + exact Sinz 2005 sequential cardinality counters) are executed in auditable Python scripts (`certify_b53_drat.py`, `certify_b53_wsl.py`) rather than formalized inside Lean 4.
   - The **UNSAT refutation of all 2,759 canonical pairs** is independently verified by the standard C proof checker `drat-trim` (`rc = 0`, `s VERIFIED`) rather than replayed inside Lean 4's kernel.
2. **Scope Relative to Erdős Problem #142:**
   Certifying $B = 53$ UNSAT proves $r_5(\mathbb{F}_5^3) \le 125 - 54 = 71$ (since every 5-AP-free subset of $\mathbb{F}_5^3$ has an affine line-blocking complement). The exact value of $r_5(\mathbb{F}_5^3)$ (whether $70$ or $71$, i.e. $B = 54$ vs. $B = 55$) remains open; `ag35_B54_forced_large_plane` provides the concrete Lean 4 structural reduction for $B = 54$, while the full $B = 54$ SAT/DRAT campaign is left for future compute.
3. **Storage of Raw DRAT Proofs:**
   Because the 2,759 binary DRAT proofs total multiple gigabytes on disk (and even 25 archived ASCII `.drat` specimens total ~358 MB), raw `.drat` files are not committed as git blobs (per Build Standard A24). Instead, per-pair cryptographic SHA-256 digests (`cnf_sha256`, `drat_sha256`), step counts, timings, and Merkle roots are recorded in `b53_drat_certification_receipt.json` and `drat_specimens_replay_receipt.json`, and every pair is deterministically reproducible via `certify_b53_wsl.py` or `replay_drat_specimens.py`.
4. **Publication Status:**
   This is an independent open-science preprint, Lean 4 formalization, and DRAT-trim certification package; it has not undergone journal peer review and no external DOI is fabricated.
