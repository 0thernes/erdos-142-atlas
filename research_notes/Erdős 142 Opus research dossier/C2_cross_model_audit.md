# C2 — Cross-model audit of the Codex ("Astra 6.2") computations for Erdős #142

*Auditor: Opus cross-model audit agent (Claude, Opus 5.5), 2026-11-29 (PST). Scope set by the workflow: the files `half_extension.py`, `half_extension.json` (top level) and `erdos142-codex-computation/finite_range.py`, `certificates.json`, plus everything they depend on or that claims something about them (`verify_halves.py`, `critical_orbit.py`, `constraint_cores.py/.json`, `period19.py`, `erdos142-codex-computation/README.md`, `ERDOS_142.md`, `SCALE_COMPARISON.md`). Authorship "Codex / Astra 6.2" is inferred from folder names and file text. I did not edit, move, rename or delete any file I did not create. Every script was run on a byte-identical copy inside `erdos142-opus-computation/cross_model_audit/copies/`.*

**Tags.** **[PROVEN]**: a proof is given here, or in a source I opened and checked, or the statement is an exact finite computation reproduced by at least two independent implementations. **[OBSERVED]**: an exact fact about the finite range that was computed, with no claim beyond that range. **[HEURISTIC]**: a supported but unproven inference. **[SPECULATION]**: an idea or guess.

---

## 0. Verdict in one table

| Question | Answer |
|---|---|
| Do the two scripts reproduce their JSON outputs? | **Yes, byte-identically.** `half_extension.json` regenerated in 0.4–0.6 s with SHA-256 `edf5b8fb…1124` unchanged. `certificates.json` regenerated in 51 s with SHA-256 `d2268688…5c28` unchanged. `finite_range.py verify` passes all 24 certificates (21 s; also under Python 3.9). |
| Are the numbers right? | **Yes, every number I checked.** All 24 densities match three independent methods: Howard policy iteration with an independent potential certificate on all 24, Karp's theorem on 15, and an exhaustive periodic search on 17. They also match the published Raff–Zeilberger table. All 50 half-extension rows match an independent right-to-left solver, OEIS A003002/3/4 (100 values) and A262347 (20 + 20 counts). |
| Bugs or off-by-ones in the computational core? | **None found.** Step ranges `1..D`, the window width `(k−1)D`, the modular periodic check, the AP definition (positive step, k terms), the certificate inequality and the uniqueness argument are all consistent (§5). |
| Discrepancies? | Minor ones only: a dangling reference that was fixed during the audit, a conservative caveat, information lost by reducing fractions, side effects in `generate`, and imprecisions in the *published literature* (§5.2). |
| New results from the audit | (i) Vertex and edge counts are exactly the OEIS sequences A051013/A066369 at W and L. (ii) The Codex prefix constant equals the exact optimum C* in 24/24 cases. (iii) The Raff–Zeilberger *unreduced* denominators are exactly the eventual quasi-periods of R_{k,D}(n), in 24/24 cases. (iv) The Raff–Zeilberger quasi-linearity holds only after transients of up to n₀ = 361. (v) Every optimal periodic orbit is classified for all 24 cases. The 2024 addendum's word lists match exactly at the lengths it searched, but it misses one primitive period-8 orbit at D = 3 and 24 primitive period-24 orbits at D = 11. (vi) A sharper r_k-only sandwich, using min over n ≤ L and a cyclic embedding, is exact in 16 of 24 cases on the lower side. (vii) A price-of-commitment/doubling-defect lemma, and a proof that the dyadic average of the relative doubling defect tends to 0. (viii) The D = 19 periodic check is extended from period 40 to period 68, with no improvement on 8/27. |
| Can either approach give the asymptotic formula? | **No new asymptotic information in principle.** The finite-range density is equivalent to r_k(N)/N up to a factor k/(k−1) at matched scales, and ratio-one transfer holds iff slow variation holds, which is open. The method is also computationally dominated (§6.7). |

---

## 1. File inventory with hashes

Start inventory: **2026-11-29T21:34:03.802−08:00**. The end inventory and the start/end diff are in `cross_model_audit/inventory/`. The rows below are the audited non-Opus artifacts at the start. "Modified" is the file's own last-write time.

| Path | Bytes | Modified | SHA-256 |
|---|---:|---|---|
| `half_extension.py` | 5652 | 21:20:15.600 | `d7d11b6bb0fbfbbece42b8f81fee90c7a5478a17b6363b5b3f206016a8dd8232` |
| `half_extension.json` | 48052 | 21:20:32.313 | `edf5b8fbccf771e13b7463371f8bcd4d77caece2c75cbda0cafca7e9eb2b1124` |
| `verify_halves.py` | 3362 | 21:22:35.527 | `6285238d3db8df95084947e3e4f305e76982f41af6d8b0bfa44e679508ad096b` |
| `plot_halves.py` | 2266 | 21:23:50.195 | `c8eef3a110797e10bc92963b77318285e7d2302923098913e71677b9e12d3801` |
| `half-extension.png` | 84041 | 21:24:08.267 | `c8f5cf46beff6d47d41fc10c5cc7dcac9614e4937d9104641f85c5adf2427eaa` |
| `SCALE_COMPARISON.md` | 10428 | 21:24:06.278 | `76410e083e353f28d680b7a0f4ef7b0bb5acdb8f174b392ca278dbd494b27003` |
| `FRONTIER.md` | 10761 | 21:25:36.725 | `714bb258e65dc0125647151259d489140e9861339d25f87bdd788e876c894c0f` |
| `ERDOS_142.md` | 11778 | 21:32:23.112 | `84f65145a4c6b82fad0e64fd861eb2e54fbb486aecbaaf8030a9b29e032ff14a` |
| `RESEARCH_ROUTES.md` | 18183 | 21:32:57.899 | `c4008cb6f4186bf4ac25e8abf216c20620a342bb3ff6261a3426c8a78dad5dd4` |
| `build_report.py` | 3299 | 21:31:07.744 | `ce231f90ed495d75a588122e278a9b79520478b316fc90fe30aa13c1d4859eff` |
| `Erdos-142-research.pdf` | 442267 | 21:31:14.923 | `e088b2dc4d9fcb8544cc1279bba61f590273d31fc13e114366b78c25379d8495` |
| `REPORT FROM ABLITERATED GLM 5.3.txt` | 44705 | 21:30:40.370 | `c8c644733ef5c5007d3c1b234369809f10d6d8447aa37232bf14d18831463244` |
| `erdos142-codex-computation/finite_range.py` | 8640 | 21:17:56.577 | `c1c95374f12135125b506f10721e56b21b6a7fdfc21bcfa831ebf00a27892a90` |
| `erdos142-codex-computation/certificates.json` | 7398 | 21:18:49.720 | `d22686884a5c39f4271dd05ffd52c64c92d25bb6b16bee70fadec74b757c5d28` |
| `erdos142-codex-computation/constraint_cores.py` | 4690 | 21:18:45.644 | `459b26be102fbbc0b165bc2e6fc8480ae42fd531c9bd0bbfd754a554bb61ac30` |
| `erdos142-codex-computation/constraint_cores.json` | 9074 | 21:18:54.442 | `48d3029b7204ca9740b5b948ce6eadf1673d9cb3353896c509519a3913c76404` |
| `erdos142-codex-computation/critical_orbit.py` | 4993 | 21:31:58.670 | `ab482bff27f2d0ad87e4fe36edc4fe066629e4c88814b7edbce35a17bcd73051` |
| `erdos142-codex-computation/README.md` | 9027 | 21:33:50.443 | `4dbd397861cd38857fa03cdef4f3cdcde5c0fc749708eb9760c1f4f0f5517ce2` |

**Changes during the audit** (full list in `inventory/`):
- `period19.py` (1989 B, SHA-256 `823b34d6…6f25`) **appeared at 21:35:49**, 1 min 46 s after my start inventory. It is referenced by `ERDOS_142.md`. At 21:34 the reference was dangling; it is now resolved and reproduced (§4.7).
- `ERDOS_142.md` was rewritten at 21:36:29 (now 14620 B, `fca22c61…a6ef`). The claims I audit are unchanged.
- `erdos142-codex-computation/README.md` was rewritten at 21:35:05 (now 8995 B, `3de41c19…a4a`). The edits are formatting and math markup; the claims are unchanged.
- The audited computational files were **not modified** between start (21:34) and end (22:32), confirmed by SHA-256 in `inventory/inventory_diff.txt`. These are `half_extension.py/.json`, `verify_halves.py`, `finite_range.py`, `certificates.json`, `critical_orbit.py`, `constraint_cores.py/.json`, `plot_halves.py` and `half-extension.png`. `SCALE_COMPARISON.md`, `FRONTIER.md` and `RESEARCH_ROUTES.md` were also unchanged.
- Changed during the audit (outside my scope or presentation only): `build_report.py`, `Erdos-142-research.pdf` (rebuilt), `REPORT FROM ABLITERATED GLM 5.3.txt` (44705 → 54097 B), and several mcode-lab and opus-dossier files.
- Other agents created **248 new files** outside this folder and `.git` during the audit: Neon 4, GLM, mcode-lab, sibling Opus tracks, and repository scaffolding. At about 22:14 the whole project folder became a **git repository with a remote** (338 internal `.git` files at the end), so intermediate states of this audit folder may have been committed by another agent. `cross_model_audit/MANIFEST.sha256`, written last, is the authoritative state of my files.
- `opus-dossier/lab/half_extension_rerun2.json` (a sibling Opus file) was deleted by its owner during the audit.

---

## 2. What each artifact computes and claims

### 2.1 `half_extension.py` → `half_extension.json` (50 rows)

Mathematically, for k ∈ {3, 4, 5} and m ≤ (20, 16, 14) respectively, the script computes:
- r_k(m) and r_k(2m), the maximum size of a k-AP-free subset of an interval (positive step, k distinct terms).
- The family 𝓛(m) of **all** maximum k-AP-free subsets of [1, m] (`optimal_left_count` = |𝓛(m)|).
- For each L ∈ 𝓛(m), the best completion T(L) = r_k(m) + max{|R| : R ⊆ [m+1, 2m], L ∪ R k-AP-free}.
- `completion_histogram`: the multiset {T(L)}. `witness_per_total`: one witness per value. `full_witness`: one optimal set of [1, 2m].
- `template_test` (only (3,12) and (5,8)): the best |L′ ∪ (R′ + m)| over L′, R′ that are subsets of some maximum set of [m].

**Algorithm.** Depth-first search over the *next selected site* in increasing order. A progression is tested when its **largest** term is added (`predecessor_masks`). Pruning uses `size + r_k(stop − site)`, where the caps r_k(t) are computed bottom-up with no circularity. For 2m ≤ 16 the script also brute-forces all 2^{2m} words. **Python ≥ 3.10** (`int.bit_count`); I confirmed it fails under 3.9.

**Claims made from it** (`ERDOS_142.md` §"What a locally optimal choice can cost"):
- (H1) In 9 of 50 cases no optimal left half extends to a global optimum.
- (H2) The table rows for (3,7), (3,12), (3,14), (3,18), (3,20) and (4,15).
- (H3) At (3,14) the unique optimal left half is {1,2,4,5,10,11,13,14}, its best extension adds only {28}, and {1,2,4,8,9,11,19,22,23,26,28} is an 11-point solution.
- (H4) Reflection rules out an optimal right half in any 11-point solution.
- (H5) The ternary saturation lemma.
- (H6) The template values 9 vs 10 at (3,12) and 12 vs 13 at (5,8).
- (H7) "Two exhaustive integer algorithms checked the global and constrained optima."

### 2.2 `finite_range.py` → `certificates.json` (24 records)

**Objects.** R_{k,D}(n) is the maximum number of 1s in an n-letter 0/1 word with no k ones at x, x+d, …, x+(k−1)d for 1 ≤ d ≤ D. The density is δ_k(D) = lim R_{k,D}(n)/n. Codex and Raff–Zeilberger call it α_{k,D}; `SCALE_COMPARISON.md` calls it β_k(D). Cases: k = 3 with D ≤ 13, k = 4 with D ≤ 6, k = 5 with D ≤ 5.

**Algorithm.**
1. `build_graph`: BFS from the zero state over windows of the last W = (k−1)D bits, newest bit = LSB. Appending 1 is forbidden iff the bits at j·d − 1 (j = 1..k−1) are all set for some d ≤ D. Edge weight is the appended bit.
2. `find_density`: max-plus value iteration F_{t+1}(v) = max_{u→v} F_t(u) + w(v) from F_0 ≡ 0. When the min-normalised vector repeats (F_t = F_s + c), the maximum cycle mean is λ* = c/(t − s). This is rigorous for an irreducible max-plus matrix (§5.1).
3. `get_potential`: Bellman–Ford-type relaxation h(v) = max(0, max_{u→v} h(u) + q·w(v) − p) until a fixed point. The fixed point satisfies h(v) − h(u) ≥ q·b − p on every edge, which is the upper-bound certificate for p/q.
4. `tight_cycle`: a cycle of tight edges gives a periodic word of density exactly p/q, stored as its canonical rotation.
5. `check` (verify mode): rebuilds the graph with **strings**, re-runs the relaxation for `potential_iterations` rounds, and checks every edge inequality, the counts, `prefix_excess_numerator` = max h − h(0), the word density, avoidance of all steps 1..D at every phase, and `first_progression`.

**Claims** (README): the 24-value table; "all 24 numerical equalities are independent replications" of Raff–Zeilberger; the finite prefix bound qR(n) ≤ pn + C, which "can exceed the best possible one"; uniqueness of the 177-orbit at D = 12; three 19-orbits at D = 13; 6/19 for 13 ≤ D ≤ 18; 8/27 ≤ α_{3,19} ≤ 875/2774; the 54/202 classification of step subsets of {1..8}; the plateau theorem (first break at the smallest prime factor of k); and the sandwich r_k(L)/(L+D) ≤ α_{k,D} ≤ r_k(L)/L.

### 2.3 Satellites
- `verify_halves.py` is an upper-bound verifier: every legal pair of halves above the claimed optimum is rejected, and the histograms are rebuilt. It was written by the same model.
- `critical_orbit.py` proves uniqueness by contracting the proposed cycles and topologically sorting the tight graph, and derives the D = 19 slack bound.
- `constraint_cores.py` classifies all 256 subsets of {1..8}.
- `period19.py` computes the maxima over periodic words of period ≤ 40 at D = 19.
- `SCALE_COMPARISON.md` contains the theory: the sandwich, a "ratio → 1 outside log-density zero" theorem, and the slow-variation equivalence.

---

## 3. Reproduction (all runs on copies, `py -3.12 -B`)

| Run | Time | Result | Output vs original |
|---|---:|---|---|
| `half_extension.py --output …` (twice) | 0.44–0.64 s | exit 0 | **byte-identical** (`edf5b8fb…`) |
| `verify_halves.py` | 13.3 s | "Verified all 50 interval optima, extension histograms, and witnesses." | — |
| `finite_range.py generate` (full default range, no reduction needed) | 50.7 s | 24 lines printed, densities as stored | **byte-identical** `certificates.json` (`d2268688…`) |
| `finite_range.py verify` | 21.4 s (Python 3.9: 46.0 s) | "Verified all 24 certificates." | — |
| `critical_orbit.py` | 9.8 s | D=12: 108305 tight edges, 96671 quotient vertices; D=13: three 19-cycles, 229411 tight edges, 204326 vertices; step-13 repair: 10 starts, 8 deletions; D=19 bound 875/2774 | matches README |
| `constraint_cores.py verify` | 2.5 s | 54 / 202; 13 minimal sufficient, 19 maximal insufficient families | matches README |
| `period19.py` (appeared mid-audit) | 1.9 s | maxima [5,6,6,6,6,7,7,8,8,8,8,8,8,8,8,9,8,10,8,10,11] for p = 20..40; best 8/27 | matches its own assertion |
| `half_extension.py` under Python 3.9 | — | `AttributeError: bit_count` (expected; `ERDOS_142.md` correctly says 3.10+) | — |

No range reduction was needed: every default range finished within the 10-minute time box. Logs are in `cross_model_audit/logs/`.

---

## 4. Independent cross-checks

### 4.1 OEIS (b-files downloaded 2026-11-29 into `cross_model_audit/oeis_downloads/`)

`oeis_crosscheck.py` was run with `-I`; results are in `results_oeis_crosscheck.json`.
- **100/100** values r_k(m), r_k(2m) in `half_extension.json` agree with A003002 (k=3), A003003 (k=4) and A003004 (k=5). **[PROVEN]**
- **20/20** Codex `optimal_left_count` values for k = 3 agree with **A262347** (number of maximum 3-AP-free subsets of [n]). My own counts of global optima of [2m] (n = 2, 4, …, 40) agree with A262347 at **20/20** even arguments. **[PROVEN]**
- **24/24** graph sizes: V(k,D) = I_k((k−1)D) and E(k,D) = I_k((k−1)D + 1), where I_k(n) is the number of k-AP-free subsets of [n]. For k = 3 this is A051013 (e.g. D = 13: 204380 = A051013(26), 293822 = A051013(27)); for k = 4 it is A066369. For k = 5 I found no OEIS entry by search and checked against my own enumeration (1, 2, 4, 8, 16, 31, 61, 120, 236, 456, 880, 1716, 3345, 6389, 12221, 23367, 45132, 85903, 163391, 310713, 590631, 1106528). Theorem D (§6.4) explains why. **[PROVEN]**
- The b-file hashes for A003002–A003005 equal those of the copies fetched independently by the sibling `opus-dossier` (e.g. b003002 `6efd1e6a…`), so the two downloads agree.

### 4.2 Densities by a different algorithm (`independent_density.py`, 68 s for all 24 cases)

This code shares nothing with `finite_range.py`:
- Window encoding is oldest bit first.
- Vertices come from a DFS enumeration of all AP-free windows, and reachability and co-reachability from zero are then checked: 24/24 strongly connected.
- The exact maximum cycle mean comes from **Howard policy iteration** in max-plus algebra, with integer-scaled biases and at most 27 iterations.
- An **independent "future" potential** X(v) − X(u) ≥ q·b − p (opposite orientation to the Codex h) is checked on **every edge**.
- **Karp's theorem** is applied with integer cross-multiplication for V ≤ 5000.
- An **exhaustive periodic search** (maximum independent set of the residue hypergraph, periods ≤ 24) covers every case with (k−1)D ≤ 16.

Table A — finite-range results:

| k | D | Codex δ | R–Z table | Howard | Karp | periodic ≤24 | V = I_k((k-1)D) | E = I_k(L) | C (Codex) | C* exact | quasi-period | transient n0 | optimal orbits (lengths) |
|---:|---:|---|---|---|---|---|---:|---:|---:|---:|---:|---:|---|
| 3 | 1 | 2/3 | 2/3 | 2/3 | 2/3 | 2/3 | 4 | 7 | 2 | 2 | 3 | 0 | 1 (3) |
| 3 | 2 | 2/3 | 2/3 | 2/3 | 2/3 | 2/3 | 13 | 23 | 2 | 2 | 3 | 0 | 1 (3) |
| 3 | 3 | 1/2 | 4/8 | 1/2 | 1/2 | 1/2 | 40 | 65 | 3 | 3 | 8 | 0 | 2 (4, 8) |
| 3 | 4 | 4/9 | 4/9 | 4/9 | 4/9 | 4/9 | 106 | 169 | 16 | 16 | 9 | 1 | 3 (9) |
| 3 | 5 | 4/9 | 4/9 | 4/9 | 4/9 | 4/9 | 278 | 443 | 16 | 16 | 9 | 1 | 3 (9) |
| 3 | 6 | 4/9 | 4/9 | 4/9 | 4/9 | 4/9 | 705 | 1117 | 16 | 16 | 9 | 1 | 3 (9) |
| 3 | 7 | 4/9 | 4/9 | 4/9 | 4/9 | 4/9 | 1760 | 2692 | 16 | 16 | 9 | 1 | 3 (9) |
| 3 | 8 | 4/9 | 4/9 | 4/9 | 4/9 | 4/9 | 4151 | 6314 | 16 | 16 | 9 | 10 | 3 (9) |
| 3 | 9 | 2/5 | 4/10 | 2/5 | – | – | 9526 | 14127 | 12 | 12 | 10 | 21 | 1 (10) |
| 3 | 10 | 4/11 | 4/11 | 4/11 | – | – | 20944 | 30848 | 32 | 32 | 11 | 57 | 5 (11) |
| 3 | 11 | 1/3 | 8/24 | 1/3 | – | – | 45589 | 66495 | 10 | 10 | 24 | 71 | 30 (12, 24) |
| 3 | 12 | 56/177 | 56/177 | 56/177 | – | – | 96847 | 140840 | 632 | 632 | 177 | 361 | 1 (177) |
| 3 | 13 | 6/19 | 6/19 | 6/19 | – | – | 204380 | 293822 | 68 | 68 | 19 | 158 | 3 (19) |
| 4 | 1 | 3/4 | 3/4 | 3/4 | 3/4 | 3/4 | 8 | 15 | 3 | 3 | 4 | 0 | 1 (4) |
| 4 | 2 | 2/3 | 2/3 | 2/3 | 2/3 | 2/3 | 56 | 103 | 4 | 4 | 3 | 8 | infinitely many (branching SCC) |
| 4 | 3 | 2/3 | 8/12 | 2/3 | 2/3 | 2/3 | 364 | 668 | 4 | 4 | 12 | 0 | 1 (12) |
| 4 | 4 | 3/5 | 3/5 | 3/5 | 3/5 | 3/5 | 2233 | 3987 | 10 | 10 | 5 | 25 | 2 (5) |
| 4 | 5 | 4/7 | 4/7 | 4/7 | – | 4/7 | 12903 | 22601 | 16 | 16 | 7 | 44 | 2 (7) |
| 4 | 6 | 4/7 | 4/7 | 4/7 | – | – | 71583 | 125184 | 16 | 16 | 7 | 43 | 2 (7) |
| 5 | 1 | 4/5 | 4/5 | 4/5 | 4/5 | 4/5 | 16 | 31 | 4 | 4 | 5 | 0 | 1 (5) |
| 5 | 2 | 4/5 | 4/5 | 4/5 | 4/5 | 4/5 | 236 | 456 | 4 | 4 | 5 | 0 | 1 (5) |
| 5 | 3 | 4/5 | 4/5 | 4/5 | 4/5 | 4/5 | 3345 | 6389 | 4 | 4 | 5 | 0 | 1 (5) |
| 5 | 4 | 4/5 | 4/5 | 4/5 | – | 4/5 | 45132 | 85903 | 4 | 4 | 5 | 0 | 1 (5) |
| 5 | 5 | 2/3 | 16/24 | 2/3 | – | – | 590631 | 1106528 | 10 | 10 | 24 | 27 | 3 (12, 24) |

Notes on Table A:
- The "R–Z table" column is transcribed from the published paper. I opened the PDF; the fractions are as printed, often **unreduced**.
- All 24 densities agree across every method that was run. **[PROVEN]**
- All 24 Codex words pass my integer-position avoidance test. For (3,12) my Howard run independently found the **same** 177-word up to rotation, and for (3,13) the same 19-word.
- The periodic search confirms the minimal optimal periods. One notable case is (4,3): density 2/3 (reduced denominator 3) has **minimal optimal period 12**, and no period < 12 reaches 2/3. **[PROVEN]**

### 4.3 Exact prefix sequences R_{k,D}(n) (`sandwich_and_prefix.py`, 23 s)

R_{k,D}(n) is computed by max-plus dynamic programming from the all-zero history until the max-normalised state vector repeats, which proves eventual periodicity rigorously. As a separate check, a plain branch and bound over words with steps ≤ D agrees for all n ≤ min(34, L + 24) on all 17 cases with (k−1)D ≤ 16 (0 mismatches). This extends the check beyond L, where OEIS no longer applies.
- **R_{k,D}(n) = r_k(n) (OEIS) for every n ≤ L = (k−1)D + 1, in 24/24 cases.** This ties the graph semantics to external ground truth. **[PROVEN]**
- **Prefix constants.** The exact optimal constant C* = sup_n (q·R(n) − p·n) **equals the Codex constant C = max h − h(0) in all 24 cases**. The README caveat "can exceed the best possible one" is true in general but never happens here. **[OBSERVED]** Where C* is attained:
  - k = 3, D ∈ {9, 10, 12, 13}: only at n = 14. For D = 11 at n ≡ 14 (mod 24). For 4 ≤ D ≤ 8 at n ∈ {5, 14, 23, …}.
  - k = 4, D ≥ 4: at n = 10.
  - k = 5, D = 5: at n ≡ 19 (mod 24).

  So, for example, **r_3(n) ≤ (6n + 68)/19 for all n, with equality at n = 14**, and r_3(n) ≤ (56n + 632)/177 with equality at n = 14. The binding point n = 14 is exactly where the ternary set 1 + C₃ = {1,2,4,5,10,11,13,14} is the unique maximum set (A262347(14) = 1). This is the same set that blocks the half-extension at m = 14 (§6.5). **[PROVEN for these cases]**
- **Quasi-periods.** The minimal eventual P with R(n + P) = R(n) + P·δ equals the **denominator printed in the Raff–Zeilberger table in 24/24 cases**: 4/8 → 8, 8/12 → 12, 4/10 → 10, 8/24 → 24, 16/24 → 24, and so on. The unreduced R–Z fractions therefore encode quasi-periods, and the reduced Codex fractions lose that information. **[OBSERVED]**
- **Transients.** Quasi-linearity starts only after n₀ (Table A), with n₀ up to **361** for (3,12). Explicitly R_{3,12}(537) − R_{3,12}(360) = 173 − 116 = 57 ≠ 56, while R(n + 177) = R(n) + 56 holds for all n ≥ 361 and fails for 34 values of n < 361. **[PROVEN, exact computation]**

### 4.4 Classification of all optimal periodic orbits (`uniqueness_check.py`, 31 s)

Method: tight subgraph under **my** potential X, then iterative Tarjan SCCs. Every optimal cycle is tight under *any* valid potential, so the closed walks of the tight graph are exactly the optimal periodic words. Results (Table A, last column):
- **(3,12): exactly one orbit, the 177-word.** This independently confirms the Codex contraction and toposort uniqueness proof with a different potential and a different algorithm. **[PROVEN]**
- **(3,13): exactly three orbits**, `0000000010110001101`, `0000000101001100101` and `0000010100000110011`. These are character-for-character the three words in the authors' 2024 output `oENDREplus1.txt` (downloaded; SHA-256 `d32b579f…bc5c`). **[PROVEN]**
- For **every** D in the addendum (D = 1–11 and 13), the addendum's word list, put in canonical rotation, is **exactly** the set of my optimal orbits of the length it searched. Checked programmatically on all 12 lists. **[PROVEN]**
- (3,4)–(3,8): three period-9 orbits; (3,9): one; (3,10): five; nothing else.
- (3,3): besides the addendum's `0011` there is a second, **primitive period-8 orbit `00011011`**. The addendum searched only length 4. This orbit explains the R–Z table's 4/8 and the quasi-period 8. **[PROVEN]**
- **(3,11): 30 orbits.** Six have period 12; they are exactly the six words the addendum lists for D = 11, where it searched only length 12. The other **24 are primitive orbits of period 24** that are not in the addendum. They explain the R–Z table's 8/24 and the quasi-period 24. **[PROVEN]**
- (4,2): a **branching** tight SCC, so there are infinitely many optimal periodic words. (5,5): one period-12 orbit and two primitive period-24 orbits. (4,3): a single period-12 orbit.

### 4.5 Half-extension by a different algorithm (`half_extension_independent.py`, about 2 s)

Positions are decided **right to left** with binary branching. Each AP is tested when its **smallest** undecided term is set. Completions are tested at the smallest right-half term of each crossing AP. Witnesses go through a third, set-based AP checker. **All 50 rows match exactly**: `half_optimum`, `full_optimum`, `optimal_left_count` and `completion_histogram`, and every Codex witness is AP-free with the stated sizes. **[PROVEN]**

Checks of the satellite claims:
- (H1) 9/50 is correct: (3,12), (3,13), (3,14), (3,15), (3,16), (3,17), (3,20), (4,13) and (4,15). **[PROVEN]**
- (H3) The 11-point set is AP-free and has 6 points in {1,…,14}, and the unique optimal left half is AP-free. Its blocked set in [15, 28] is {15, …, 27}, leaving only 28. **[PROVEN]**
- (H4) All 36 optima of [28] have left sizes 5 or 6 (so right sizes 6 or 5), never 8. **[PROVEN]**
- (H5) The saturation lemma is confirmed numerically for t ≤ 6, and the proof in `ERDOS_142.md` is correct. **[PROVEN]**
- (H6) The template values reproduce.
- (H7) is true as stated, but generator and verifier come from the same author. Common-mode risk is now removed by this independent run plus OEIS.

Extension (columns "# global optima" and "left sizes"): the full distribution of left-half sizes over **all** global optima of [2m]. In particular s*(m) = r(m) − max_{A optimal} |A ∩ [1, m]| takes the values 1 at (3,12), (3,13), (3,16), (3,17), (3,20), (4,13), (4,15) and 2 at (3,14), (3,15). **[OBSERVED]**

<details><summary>Table B — all 50 half-extension rows (independent recomputation; "yes" = identical to Codex)</summary>

| k | m | r(m) | r(2m) | Δ=2r(m)−r(2m) | optimal halves | completion histogram (total: count) | PoC | worst loss | # global optima of [2m] | left sizes of global optima (size: count) | Codex row matches |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---|
| 3 | 1 | 1 | 2 | 0 | 1 | 2: 1 | 0 | 0 | 1 | 1: 1 | yes |
| 3 | 2 | 2 | 3 | 1 | 1 | 3: 1 | 0 | 0 | 2 | 1: 1, 2: 1 | yes |
| 3 | 3 | 2 | 4 | 0 | 3 | 4: 3 | 0 | 0 | 4 | 2: 4 | yes |
| 3 | 4 | 3 | 4 | 2 | 2 | 4: 2 | 0 | 0 | 25 | 1: 4, 2: 17, 3: 4 | yes |
| 3 | 5 | 4 | 5 | 3 | 1 | 5: 1 | 0 | 0 | 24 | 1: 1, 2: 11, 3: 11, 4: 1 | yes |
| 3 | 6 | 4 | 6 | 2 | 4 | 5: 1, 6: 3 | 0 | 1 | 25 | 2: 5, 3: 15, 4: 5 | yes |
| 3 | 7 | 4 | 8 | 0 | 10 | 6: 5, 7: 4, 8: 1 | 0 | 2 | 1 | 4: 1 | yes |
| 3 | 8 | 4 | 8 | 0 | 25 | 6: 3, 7: 14, 8: 8 | 0 | 2 | 14 | 4: 14 | yes |
| 3 | 9 | 5 | 8 | 2 | 4 | 6: 2, 7: 1, 8: 1 | 0 | 2 | 97 | 3: 1, 4: 95, 5: 1 | yes |
| 3 | 10 | 5 | 9 | 1 | 24 | 7: 7, 8: 16, 9: 1 | 0 | 2 | 2 | 4: 1, 5: 1 | yes |
| 3 | 11 | 6 | 9 | 3 | 7 | 8: 6, 9: 1 | 0 | 1 | 62 | 3: 1, 4: 30, 5: 30, 6: 1 | yes |
| 3 | 12 | 6 | 10 | 2 | 25 | 8: 16, 9: 9 | **1** | 2 | 2 | 5: 2 | yes |
| 3 | 13 | 7 | 11 | 3 | 6 | 9: 6 | **2** | 2 | 2 | 5: 1, 6: 1 | yes |
| 3 | 14 | 8 | 11 | 5 | 1 | 9: 1 | **2** | 2 | 36 | 5: 18, 6: 18 | yes |
| 3 | 15 | 8 | 12 | 4 | 4 | 9: 1, 10: 3 | **2** | 3 | 1 | 6: 1 | yes |
| 3 | 16 | 8 | 13 | 3 | 14 | 9: 3, 10: 6, 11: 4, 12: 1 | **1** | 4 | 2 | 6: 1, 7: 1 | yes |
| 3 | 17 | 8 | 13 | 3 | 43 | 9: 3, 10: 14, 11: 16, 12: 10 | **1** | 4 | 14 | 6: 7, 7: 7 | yes |
| 3 | 18 | 8 | 14 | 2 | 97 | 9: 3, 10: 17, 11: 28, 12: 44, 13: 4, 14: 1 | 0 | 5 | 2 | 6: 1, 8: 1 | yes |
| 3 | 19 | 8 | 14 | 2 | 220 | 9: 2, 10: 14, 11: 59, 12: 97, 13: 41, 14: 7 | 0 | 5 | 86 | 6: 18, 7: 50, 8: 18 | yes |
| 3 | 20 | 9 | 15 | 3 | 2 | 12: 2 | **3** | 3 | 20 | 7: 10, 8: 10 | yes |
| 4 | 1 | 1 | 2 | 0 | 1 | 2: 1 | 0 | 0 | 1 | 1: 1 | yes |
| 4 | 2 | 2 | 3 | 1 | 1 | 3: 1 | 0 | 0 | 4 | 1: 2, 2: 2 | yes |
| 4 | 3 | 3 | 5 | 1 | 1 | 5: 1 | 0 | 0 | 2 | 2: 1, 3: 1 | yes |
| 4 | 4 | 3 | 6 | 0 | 4 | 5: 1, 6: 3 | 0 | 1 | 4 | 3: 4 | yes |
| 4 | 5 | 4 | 8 | 0 | 3 | 7: 2, 8: 1 | 0 | 1 | 1 | 4: 1 | yes |
| 4 | 6 | 5 | 8 | 2 | 2 | 8: 2 | 0 | 0 | 32 | 3: 7, 4: 18, 5: 7 | yes |
| 4 | 7 | 5 | 9 | 1 | 9 | 8: 3, 9: 6 | 0 | 1 | 30 | 4: 15, 5: 15 | yes |
| 4 | 8 | 6 | 10 | 2 | 4 | 9: 1, 10: 3 | 0 | 1 | 45 | 4: 11, 5: 23, 6: 11 | yes |
| 4 | 9 | 7 | 11 | 3 | 2 | 11: 2 | 0 | 0 | 100 | 4: 10, 5: 40, 6: 40, 7: 10 | yes |
| 4 | 10 | 8 | 12 | 4 | 1 | 12: 1 | 0 | 0 | 104 | 4: 6, 5: 29, 6: 34, 7: 29, 8: 6 | yes |
| 4 | 11 | 8 | 13 | 3 | 6 | 13: 6 | 0 | 0 | 210 | 5: 24, 6: 81, 7: 81, 8: 24 | yes |
| 4 | 12 | 8 | 14 | 2 | 32 | 13: 20, 14: 12 | 0 | 1 | 115 | 6: 25, 7: 65, 8: 25 | yes |
| 4 | 13 | 9 | 15 | 3 | 3 | 14: 3 | **1** | 1 | 80 | 7: 40, 8: 40 | yes |
| 4 | 14 | 9 | 17 | 1 | 30 | 14: 5, 15: 22, 16: 2, 17: 1 | 0 | 3 | 4 | 8: 2, 9: 2 | yes |
| 4 | 15 | 10 | 18 | 2 | 2 | 16: 2 | **2** | 2 | 2 | 9: 2 | yes |
| 4 | 16 | 10 | 18 | 2 | 45 | 16: 6, 17: 32, 18: 7 | 0 | 2 | 121 | 8: 29, 9: 63, 10: 29 | yes |
| 5 | 1 | 1 | 2 | 0 | 1 | 2: 1 | 0 | 0 | 1 | 1: 1 | yes |
| 5 | 2 | 2 | 4 | 0 | 1 | 4: 1 | 0 | 0 | 1 | 2: 1 | yes |
| 5 | 3 | 3 | 5 | 1 | 1 | 5: 1 | 0 | 0 | 4 | 2: 2, 3: 2 | yes |
| 5 | 4 | 4 | 7 | 1 | 1 | 7: 1 | 0 | 0 | 2 | 3: 1, 4: 1 | yes |
| 5 | 5 | 4 | 8 | 0 | 5 | 8: 5 | 0 | 0 | 9 | 4: 9 | yes |
| 5 | 6 | 5 | 10 | 0 | 4 | 9: 1, 10: 3 | 0 | 1 | 4 | 5: 4 | yes |
| 5 | 7 | 6 | 12 | 0 | 3 | 11: 2, 12: 1 | 0 | 1 | 1 | 6: 1 | yes |
| 5 | 8 | 7 | 13 | 1 | 2 | 13: 2 | 0 | 0 | 4 | 6: 2, 7: 2 | yes |
| 5 | 9 | 8 | 15 | 1 | 1 | 15: 1 | 0 | 0 | 2 | 7: 1, 8: 1 | yes |
| 5 | 10 | 8 | 16 | 0 | 9 | 15: 4, 16: 5 | 0 | 1 | 5 | 8: 5 | yes |
| 5 | 11 | 9 | 16 | 2 | 6 | 15: 2, 16: 4 | 0 | 1 | 112 | 7: 25, 8: 62, 9: 25 | yes |
| 5 | 12 | 10 | 17 | 3 | 4 | 16: 1, 17: 3 | 0 | 1 | 40 | 7: 5, 8: 15, 9: 15, 10: 5 | yes |
| 5 | 13 | 11 | 18 | 4 | 2 | 18: 2 | 0 | 0 | 270 | 7: 14, 8: 73, 9: 96, 10: 73, 11: 14 | yes |
| 5 | 14 | 12 | 20 | 4 | 1 | 20: 1 | 0 | 0 | 12 | 8: 1, 9: 5, 11: 5, 12: 1 | yes |

PoC = price of commitment = r(2m) − max_L T(L); worst loss = r(2m) − min_L T(L). Curiosity: at (5,14) no global optimum of [28] has exactly 10 points in [1,14]. The left sizes are 8, 9, 11, 12, symmetric under reflection, with a hole at 10. **[OBSERVED]**
</details>

### 4.6 Constraint cores (`constraint_cores_independent.py`, 34 s)

Howard plus an edge-checked potential gives the exact density of all 256 step families S ⊆ {1..8} for k = 3: **54 have density 4/9, 202 have more, 0 have less**. There are **0 disagreements** with the Codex frontier classification. The most common densities are 2/3 (66 families), 4/9 (54), 4/7 (32), 1/2 (24) and 6/11 (22). **[PROVEN]**

### 4.7 The D = 19 interval [8/27, 875/2774]

- `period19.py` reproduces. My independent branch and bound (`period_check_D19.py`, with different pruning) gives **the same 21 exact maxima for p = 20..40**. **[PROVEN]**
- Extension: no periodic word of period p ≤ **68** beats 8/27 at D = 19. The 20-minute time box ended during p = 69, when each period was taking 1.5–3 min (p = 66–68). **[PROVEN for p ≤ 68]**
- The 8/27 witness (ternary digits {0,1} mod 27) avoids **every** step d ≢ 0 (mod 27), so **8/27 ≤ δ_3(D) for all D ≤ 26**. Together with monotonicity, δ_3(D) ∈ [8/27, 875/2774] for every 19 ≤ D ≤ 26. The README states only D = 19. **[PROVEN]**
- Independently of Codex, I checked the logic of the 875/2774 bound in `critical_orbit.py` (vertex weights 38 + g on 19-cycles, longest tight path 145). It is valid, and slightly conservative because the start vertex is counted. **[PROVEN — argument checked, not re-implemented]**

---

## 5. Bugs, off-by-ones, discrepancies

### 5.1 Checklist results (code reading plus experiments)

| Item | Finding |
|---|---|
| Step range in the graph | `steps = range(1, cutoff+1)` and `forbidden` bit j·d − 1 for j = 1..k−1. The window width (k−1)·max(steps) contains the oldest term (k−1)d − 1. ✓ |
| Step range in the checker | `check()` uses width (k−1)·cutoff and indices `-1 - i*d`, i = 0..k−1, inside a string of length W + 1. ✓ Consistent with the graph. |
| Wrap-around in `word_avoids` | Checks every d ∈ steps, including d ≥ period, with indices mod period. Repeated residues are handled correctly because the integer AP is genuine. A period p ≤ D forces the all-zero word. ✓ |
| `first_progression` | Searches d ∈ [1, period]; this covers every step class mod p. The minimum step is returned. ✓ |
| AP definition | Positive integer step, k terms, ones at all k positions. Matches Raff–Zeilberger's patterns (12^d)^{k−1}1 for 0 ≤ d ≤ D − 1, i.e. steps 1..D. ✓ |
| Value-iteration rate | If F_t = F_s + c then F_{t+j} = F_{s+j} + c for all j (max-plus linearity), so lim F_t/t = c/(t − s) = λ*. The graph is strongly connected (24/24 checked), so the normalised orbit is eventually periodic and the loop terminates. The mixed `bytes`/`tuple` keys in `seen` can only delay detection, never create a false repeat. ✓ |
| `get_potential` vs `check` recursion | max(0, ·) versus max(h_prev, ·) from 0 give the **same** sequence: by induction, using that the first is nondecreasing. So `potential_iterations` rounds reproduce the fixed point. A tampered smaller count would fail the edge checks (safe). ✓ |
| Tight-cycle extraction | Live-degree stripping leaves every live vertex with a live tight successor. A vertex-simple cycle in a window graph is never a proper power. ✓ |
| Uniqueness argument (`critical_orbit`) | Every optimal cycle is tight. A non-proposed tight cycle creates a loop or a cycle in the quotient. ✓ Independently confirmed (§4.4). |
| Half-extension search | Caps r_k(stop − site) are valid and computed acyclically. `collect_all` keeps ties correctly, so no optimal set is pruned. Completions test every AP at its largest term. ✓ |
| `maximum_from_local_templates` | Exhaustive with sound pruning. The `legal` filter on subsets is redundant but harmless. ✓ |
| Python versions | `finite_range.py`, `critical_orbit.py` and `constraint_cores.py` run on 3.9, as the README claims. `half_extension.py`, `verify_halves.py` and `period19.py` need 3.10+, as `ERDOS_142.md` says. The workflow's note that "the scripts need ≥ 3.10" applies only to the second group. |

**No correctness bug was found.** **[PROVEN for the reviewed code paths, by reading plus independent agreement]**

### 5.2 Discrepancies, imprecisions and unjustified or under-justified statements (by severity)

1. **(Process, resolved mid-audit)** `ERDOS_142.md` cites `period19.py` in its text and reproduction block. The file did not exist at 21:34:03 and appeared at 21:35:49. It now reproduces and is independently confirmed (§4.7).
2. **(Caveat stated as possibility, never realised)** README: "This additive constant can exceed the best possible one." In all 24 cases C = C* exactly (§4.3). Not wrong, but the data show the stored constants are optimal.
3. **(Information loss)** The README table gives reduced fractions and calls them "independent replications" of Raff–Zeilberger. The values agree, but the R–Z unreduced denominators (4/8, 8/12, 4/10, 8/24, 16/24) are the eventual quasi-periods of R_{k,D}(n) (24/24), and reduction discards that.
4. **(Side effect in a shared folder)** `finite_range.py generate` and `constraint_cores.py generate` overwrite the JSON **next to the script**. Running them in place in a multi-agent folder would silently replace the shared artifacts. I ran only copies.
5. **(Certificates store recipes, not certificates)** Records store `potential_iterations`, not h itself (or a hash of h). Verification therefore requires re-running the same relaxation idea. `check()` is independent code but not an independent method. My Howard potential is a different certificate for the same values.
6. **(Common-mode verification)** `verify_halves.py` and `half_extension.py` come from the same model. `ERDOS_142.md`'s "two exhaustive integer algorithms" are not independent authors. This is now mitigated (§4.5, §4.1).
7. **(Understatement)** 8/27 is a lower bound for all D ≤ 26, not just D = 19. The open interval [8/27, 875/2774] applies to all 19 ≤ D ≤ 26.
8. **(Literature imprecision: R–Z paper)** The 7-page paper states R_{k,D}(Q·n + i) = P·n + a_{k,D,i} with "a between 0 and P − 1", without "eventually". For (3,12) the relation fails for 34 values of n < 361 (§4.3). For (3,1) the stated bound a ≤ P − 1 already fails (R(2) = 2 = P). The rigorous content is the eventual statement, which their Maple package checks.
9. **(Literature typo, probable)** `pdftotext` of Raff's 2009 dissertation shows **8/19** for D = 13..17 in Figure 2.7 ("Values of α_{k,D}"), while Figure 2.6 of the same thesis and the published paper give **6/19**. 8/19 is impossible because δ is nonincreasing and δ_3(12) = 56/177 < 8/19. I could not render the page image, so this rests on text extraction. Figure 2.6 does say witnesses are given "for all values except D = 12", which confirms that README claim.
10. **(Citation hygiene, outside the computational core)** The same "Pollard and OpenAI Codex" manuscript is cited under two different URLs: `open-author-production.up.railway.app/…` in `SCALE_COMPARISON.md` and `projectdiderot.com/…` in `ERDOS_142.md`/`FRONTIER.md`. Several 2026 references were **not verified by me**: Raghavan arXiv 2603.27045, the OpenAI 23 Sep 2026 manuscript, Morris–Ortega–Rué 2607.17746, Kıral (Zenodo), Korsky 2606.01780 and Dahia 2610.18859. Pre-2026 ones such as Kelley–Meka 2302.05537, Bloom–Sisask 2309.02353, Leng–Sah–Sawhney 2402.17995 and EHPS 2406.12290 are consistent with my background knowledge but were not re-opened.

---

## 6. Mathematics

**Notation.** k ≥ 3, D ≥ 1, W = (k−1)D, L = W + 1. R = R_{k,D}. δ_k(D) = lim R(n)/n. r_k(n) is the unrestricted maximum. I_k(n) is the number of k-AP-free subsets of [n].

### 6.1 Basic facts
- **Lemma 0.** R(a + b) ≤ R(a) + R(b). Hence δ_k(D) = inf_n R(n)/n (Fekete), and **R(n) ≥ δ_k(D)·n for every n**. **[PROVEN]**
- **Lemma 1.** R_{k,D}(n) = r_k(n) for n ≤ L, because a k-AP inside an interval of length n ≤ L has step ≤ (n−1)/(k−1) ≤ D. **[PROVEN]** This was verified 24/24 against OEIS (§4.3).
- **Lemma 2.** δ_k(D) = max over simple cycles of the window graph of (ones)/(length) = max_{M} ρ_k(M, D)/M. Here ρ_k(M, D) is the largest A ⊆ ℤ_M with no k-AP whose step is in {1..D} mod M (residues may repeat), and the max is attained with M ≤ I_k(W). **[PROVEN]** This is standard max-plus spectral theory plus Theorem D.

### 6.2 Theorem A (two-sided sandwich in terms of r_k only)

For all k ≥ 3 and D ≥ 1:

  max{ sup_{m≥1} r_k(m)/(m + D),  max_{1≤N≤D+1} r_k(N)/max(2N−1, D+1) }  ≤  δ_k(D)  ≤  min_{1≤n≤L} r_k(n)/n  ≤  r_k(L)/L.

Equivalently, δ_k(D) ≥ r_k(N)/(N + g), where the gap is g = D for N ≥ D + 1 and g = max(N − 1, D + 1 − N) for N ≤ D + 1. The best cyclic choice, N = ⌊D/2⌋ + 1, gives gap ⌈D/2⌉. **[PROVEN]**

*Proof.*
- (Upper) Lemma 0 and Lemma 1.
- (Padding) Repeat an extremal m-set followed by D zeros. An AP with step d ≤ D that meets two blocks has two consecutive terms at distance ≥ D + 1 > d, which is impossible. So the AP lies in one block, which is AP-free.
- (Cyclic) Let A ⊆ {0, …, N−1} be k-AP-free and M ≥ max(2N − 1, D + 1). Repeat A with period M. The residues t_j ∈ A of an AP with step d ∈ [1, D] satisfy t_{j+2} − 2t_{j+1} + t_j ≡ 0 (mod M) and |·| ≤ 2(N − 1) < M. So the t_j form an integer AP with step e ≡ d (mod M), and e ≠ 0 because 0 < d < M. That is a nonconstant AP in A, a contradiction. ∎

**Numerics** (Table C). The sandwich holds in 24/24 cases. The refined upper bound U₂ is **strictly better than r_k(L)/L in 14 cases and exact in 7**. The cyclic lower bound is **strictly better than padding in 9 cases**. The combined lower bound is **exact in 16/24**: for example δ_3(D) = 4/9 for D = 5..8 is achieved by r_3(5) = 4 inside ℤ₉, 2/5 at D = 9 by r_3(5) in ℤ₁₀, 4/11 at D = 10 by r_3(6) in ℤ₁₁, and 1/3 at D = 11 by r_3(6) in ℤ₁₂. The largest ratio upper/lower is 243/184 ≈ 1.32 at (3,13), against the theoretical 1 + D/L < k/(k−1). **[PROVEN/OBSERVED]** Bold entries in Table C equal δ.

| k | D | L | δ | U1 = r(L)/L | U2 = min r(n)/n, n≤L (at n) | Lpad = max r(m)/(m+D) (at m) | Lcyc = max r(N)/max(2N−1,D+1) (at N) | U2/max(Lpad,Lcyc) |
|---:|---:|---:|---|---|---|---|---|---|
| 3 | 1 | 3 | 2/3 | **2/3** | **2/3** (3) | **2/3** (5) | 1/2 (1) | 1 |
| 3 | 2 | 5 | 2/3 | 4/5 | **2/3** (3) | 4/7 (5) | **2/3** (2) | 1 |
| 3 | 3 | 7 | 1/2 | 4/7 | 4/7 (7) | **1/2** (5) | **1/2** (2) | 8/7 |
| 3 | 4 | 9 | 4/9 | 5/9 | 1/2 (8) | **4/9** (14) | 3/7 (4) | 9/8 |
| 3 | 5 | 11 | 4/9 | 6/11 | 1/2 (8) | 8/19 (14) | **4/9** (5) | 9/8 |
| 3 | 6 | 13 | 4/9 | 7/13 | 1/2 (8) | 2/5 (14) | **4/9** (5) | 9/8 |
| 3 | 7 | 15 | 4/9 | 8/15 | 1/2 (8) | 8/21 (14) | **4/9** (5) | 9/8 |
| 3 | 8 | 17 | 4/9 | 8/17 | 8/17 (17) | 4/11 (14) | **4/9** (5) | 18/17 |
| 3 | 9 | 19 | 2/5 | 8/19 | 8/19 (19) | 8/23 (14) | **2/5** (5) | 20/19 |
| 3 | 10 | 21 | 4/11 | 3/7 | 8/19 (19) | 1/3 (14) | **4/11** (6) | 22/19 |
| 3 | 11 | 23 | 1/3 | 9/23 | 9/23 (23) | 8/25 (14) | **1/3** (6) | 27/23 |
| 3 | 12 | 25 | 56/177 | 2/5 | 9/23 (23) | 4/13 (14) | 4/13 (7) | 117/92 |
| 3 | 13 | 27 | 6/19 | 11/27 | 9/23 (23) | 8/27 (41) | 5/17 (9) | 243/184 |
| 4 | 1 | 4 | 3/4 | **3/4** | **3/4** (4) | **3/4** (3) | 1/2 (1) | 1 |
| 4 | 2 | 7 | 2/3 | 5/7 | 5/7 (7) | **2/3** (10) | **2/3** (2) | 15/14 |
| 4 | 3 | 10 | 2/3 | 4/5 | 5/7 (7) | 8/13 (10) | 3/5 (3) | 65/56 |
| 4 | 4 | 13 | 3/5 | 9/13 | 2/3 (12) | 4/7 (10) | **3/5** (3) | 10/9 |
| 4 | 5 | 16 | 4/7 | 5/8 | 5/8 (16) | 8/15 (10) | 1/2 (3) | 75/64 |
| 4 | 6 | 19 | 4/7 | 12/19 | 11/18 (18) | 1/2 (34) | 5/11 (6) | 11/9 |
| 5 | 1 | 5 | 4/5 | **4/5** | **4/5** (5) | **4/5** (19) | 1/2 (1) | 1 |
| 5 | 2 | 9 | 4/5 | 8/9 | **4/5** (5) | 16/21 (19) | 2/3 (2) | 21/20 |
| 5 | 3 | 13 | 4/5 | 11/13 | **4/5** (5) | 8/11 (19) | 3/5 (3) | 11/10 |
| 5 | 4 | 17 | 4/5 | 14/17 | **4/5** (5) | 16/23 (19) | 3/5 (3) | 23/20 |
| 5 | 5 | 21 | 2/3 | 16/21 | 16/21 (21) | **2/3** (19) | 4/7 (4) | 8/7 |

(When several m attain Lpad, the largest m found is shown; e.g. (3,4) is attained at both m = 5 and m = 14.)

### 6.3 Transfer corollaries

- **Corollary B (order of magnitude).** For N ≥ 2 and D^N = ⌈(N−1)/(k−1)⌉:
  δ_k(D^N) ≤ r_k(N)/N ≤ (1 + D^N/N)·δ_k(D^N) ≤ (k/(k−1) + 1/N)·δ_k(D^N).
  Also r_k(N)/N ≤ (1 + D/N)·δ_k(D) for **every** D. Hence **r_k(N) = Θ_k(N·δ_k(⌈(N−1)/(k−1)⌉))**. Upper certificates (potentials) at cutoff D give upper bounds on r_k at all scales N ≥ D, with a loss factor 1 + D/N. Lower certificates (periodic words) give lower bounds on r_k(L), because δ ≤ r_k(L)/L. **[PROVEN]** Verified on 64 (k, N) pairs.
- **Proposition C (ratio-one transfer).** This is credited to `SCALE_COMPARISON.md`; I re-checked the argument. The function f(N) = r_k(N)/N is slowly varying iff δ_k is slowly varying. In that case δ_k(D) ~ f(L) ~ f(D), and conversely f(N) ~ δ_k(N/(k−1)). Proof sketch: take m = tL in Theorem A, so δ ≥ f(tL)·(1 − 1/((k−1)t)); let D → ∞, then t → ∞. **[PROVEN conditionally; the hypothesis is open]**
- I also checked `SCALE_COMPARISON.md`'s unconditional statement that δ_k(D) ~ r_k(L)/L outside a set of D of logarithmic density zero, line by line. The steps are: subadditive dyadic F, the product construction r(2mv) ≥ r(m)r(v), Rankin's F(J) ≪ J^{1/⌈log₂k⌉}, the telescoping with multiplicity 2h, and discarding shells with M_j > J^{−(1−α)/2}. They look correct. **[PROVEN by them; argument re-checked by me, not formalized]**

### 6.4 Theorem D (the state space is exactly the AP-free family)

The window graph for (k, D) has exactly **I_k((k−1)D) vertices and I_k((k−1)D + 1) edges**, and it is strongly connected. *Proof.* A window of length W contains only APs of step < D, so the admissible windows are exactly the k-AP-free subsets of [W]. Each one is reached from 0 by appending its own bits, and appending zeros returns to 0. Edges correspond to admissible windows of length L, which by Lemma 1 are the k-AP-free subsets of [L]. ∎ **[PROVEN]** Verified 24/24 against A051013/A066369/own counts. Consequence: log₂ V ≥ r_k((k−1)D), since every subset of a maximum set is a window. Any exact method over this state space therefore costs **at least 2^{r_k((k−1)D)}** states. Example: at the edge of exact knowledge (r_3(210) = 43), D = 105 would need ≥ 2^43 states. By contrast δ_3 is known exactly only up to D = 18: certified graphs exist to D = 13, and D = 14–18 follow by monotonicity from the period-19 witness. D = 18 corresponds to N = L = 37. **[PROVEN for this state space; HEURISTIC for "any method"]**

### 6.5 The ternary bottleneck (connects both artifacts)

- For k = 3 the stored constants are attained at n = 14 (§4.3), where the unique maximum set is 1 + C₃. The same set is the unique optimal left half at m = 14, and it blocks every right-half point except 28. This is the saturation lemma: every x ∈ [0, 3^t) \ C_t equals 2b − a with a < b in C_t.
- The cyclic version of C₃ mod 27 is the 8/27 witness for D ≤ 26.
- So one ternary object is simultaneously the binding point of the linear certificates (n = 14), the cause of non-extendability at m = 14, and the best known lower witness at D = 19..26. **[OBSERVED]**
- **[HEURISTIC]** Small-scale extremal structure for k = 3 is dominated by digit-restricted (Salem–Spencer) blocks. These are asymptotically far from optimal (N^{log₃2} versus N^{1−o(1)}), which is one concrete reason the small-scale data are not representative of the asymptotic regime.

### 6.6 Half-extension: what the data say about recursive structure

Let Δ(m) = 2r_k(m) − r_k(2m) ≥ 0 (the doubling defect) and PoC(m) = r_k(2m) − max_{L∈𝓛(m)} T(L).

- **Proposition F.** (a) Every optimal A ⊆ [2m] has min(|A ∩ [1,m]|, |A ∩ [m+1,2m]|) ≥ r_k(m) − Δ(m). (b) PoC(m) > 0 implies Δ(m) ≥ 2. (c) Δ(m) ≤ 1 implies PoC(m) = 0.
  *Proof.* (a) Each half has at most r_k(m) points by translation invariance. (b) If no optimal set has an optimal left half, then by the reflection x ↦ 2m + 1 − x none has an optimal right half, so r(2m) ≤ 2r(m) − 2. (c) is the contrapositive of (b). ∎ **[PROVEN]** All 9 cases with PoC > 0 have Δ ∈ {2, 3, 4, 5}.
- **Observation.** PoC(m) ≤ Δ(m) in all 50 rows, with equality at (3,20) and (4,15). **[OBSERVED; no proof known to me — an open lemma]**
- **Proposition G (dyadic heredity on average).** Write F(j) = log(2^j / r_k(2^j)). Then log(2r(2^j)/r(2^{j+1})) = −log(1 − Δ(2^j)/(2r(2^j))) ≥ Δ(2^j)/(2r(2^j)). Summing over j < J gives
  (1/J)·Σ_{j<J} Δ(2^j)/(2r_k(2^j)) ≤ F(J)/J ≪_k J^{1/⌈log₂k⌉ − 1} → 0,
  using the Behrend–Rankin lower construction. By (a), on all but o(J) dyadic scales **every optimal set has both halves within a relative (1 − ε) of optimal**. **[PROVEN]**
  The visible non-heredity is therefore pre-asymptotic *in relative terms*. Nothing forces the absolute price of commitment to vanish, and relative PoC → 0 is not implied, because PoC is not known to be bounded by Δ. **[HEURISTIC]**
- **Data scale.** From the OEIS b-files (`results_doubling_defects.json`):
  - k = 3: Δ(m) ≤ 1 only for m ∈ {1, 2, 3, 7, 8, 10} among m ≤ 105, and the mean of Δ(m)/r(m) over m ∈ [52, 105] is ≈ 0.40.
  - k = 4: Δ(m) ≤ 1 only for m ∈ {1, 2, 3, 4, 5, 7, 14} among m ≤ 71; mean ≈ 0.28.
  - k = 5: mean ≈ 0.12; k = 6: mean ≈ 0.12.

  Accessible scales are far from the regime where Proposition G bites. **[OBSERVED]**
- **[HEURISTIC]** A "renormalisation" r(2m) ≈ 2r(m) cannot be fed by local optima. Every DP or recursion that keeps only maximum states fails at 9 of 50 small cases, and keeping inclusion-maximal or subset templates also fails at (3,12) and (5,8). Any recursive scheme must carry essentially the whole window family (cf. Theorem D), so it gives no compression.

### 6.7 Could either approach yield information about the asymptotic formula?

1. **Finite range → r_k.** δ_k(D) and r_k(N)/N at N ≈ (k−1)D are interchangeable up to the explicit factor 1 + D/L < k/(k−1) (Theorem A, Corollary B). Any order-of-magnitude asymptotic for one is one for the other. A **ratio-one** asymptotic transfers iff slow variation holds (Proposition C), and slow variation of r_k(N)/N is itself open. It is known only on average over log-scales (`SCALE_COMPARISON.md`). So the finite-range model carries **the same** asymptotic information as r_k, no more. **[PROVEN]**
2. **Computation.** Exact δ_k(D) via the window graph costs ≥ 2^{r_k((k−1)D)} states (Theorem D). Exact r_3(N) is known to N = 211 (OEIS b-file; a sibling Opus C solver re-derives and extends these values, see C1), while δ_3 is known exactly only to D = 18 (L = 37). As a numerical route to asymptotics the finite-range method is **strictly dominated**. Neither data set can separate exp(−c(log N)^{1/2}) from exp(−c(log N)^{1/6})-type behaviour (see also `opus-dossier` E9 and C1 §2). **[PROVEN numbers; HEURISTIC conclusion]**
3. **Certificates as duals.** A potential is a feasible dual solution of the max-mean-cycle LP. An explicit, provably valid **family** of potentials h_D, for example built from Fourier or density-increment weights, would yield upper bounds on δ_k(D) and therefore on r_k(N) for N ≥ D (Corollary B). This is a conceivable new proof technique, of LP-duality or flag-algebra type, but none is in sight. The observed structure is not encouraging: certificate constants are pinned at tiny n (n = 14), and optimal orbits reorganise (177 → 19) under small changes. **[SPECULATION]**
4. **Half extension.** It gives no asymptotic information directly. It does supply a precise obstruction (Proposition F, the observed PoC ≤ Δ) and a precise reason the obstruction must fade on average in relative terms (Proposition G). **[PROVEN/HEURISTIC]**
5. **Answer.** Neither computation can produce, or even meaningfully test, an asymptotic formula for r_k(N). Both are useful as exact small-scale ground truth and as sources of structural counterexamples to naive recursive or greedy strategies. **[HEURISTIC]**

---

## 7. Literature I checked myself (2026-11-29)

- **Erdős #142 page** (erdosproblems.com, fetched via a scraper because direct fetch returned 403). Statement: "Prove an asymptotic formula for r_k(N)". Prize $10000 (Er81). Status open ("still far out of reach, even for k=3"). Last edited 27 Nov 2026. OEIS A003002–A003005 linked.
- **Raff & Zeilberger, "Finite Analogs of Szemerédi's Theorem"**, in *Gems in Experimental Mathematics*, Contemp. Math. 517 (2010), 313–319; arXiv:0907.2831. I opened the PDF:
  - the table of α_{k,D} (k = 3: D ≤ 17; k = 4: D ≤ 8; k = 5: D ≤ 5; k ≤ 14 for D ≤ 5, partly);
  - "α_{k,D} is non-increasing in D, and Szemerédi's theorem is equivalent to lim α_{k,D} = 0";
  - the quasi-linearity statement (see §5.2 item 8).
- **Addendum, Aug. 13, 2024** (Zeilberger's page): "(k,D)-Parisi words"; output "for k=3 and D up to 13 (skipping 12)". `oENDREplus1.txt` and `inENDREplus1.txt` are downloaded into `cross_model_audit/literature_downloads/`.
- **P. Raff, PhD thesis (Rutgers, Aug. 2009)**, "Automated Discovery and Proof in Three Combinatorial Problems", §2.9, Figures 2.6 and 2.7 (§5.2 item 9).
- **OEIS** A003002, A003003, A003004, A003005, A051013, A066369 and A262347 (b-files in `oeis_downloads/`, fetched 2026-11-29).
- A quick search (2026-11-29) found **no follow-up publication** on bounded-difference AP-free densities beyond the 2024 addendum. This is weak evidence of absence, not proof.

---

## Gaps, holes and blindspots

*None of these were dropped or merged away.*

1. **Model common-mode.** All my independent density checks use the same mathematical model, the window graph. Mitigations:
   - R(n) = r_k(n) agrees with OEIS for n ≤ L;
   - a graph-free branch and bound agrees for n ≤ min(34, L + 24) (381 values);
   - the graph-free periodic search agrees;
   - the published R–Z table agrees, including the unreduced denominators.

   A conceptual error shared by everyone, such as a different reading of "step ≤ D", remains possible in principle. It is very unlikely given that the R–Z patterns are explicit.
2. **Code-correctness basis.** Agreement among implementations is evidence, not proof. Nothing was formalised. The Lean files in other dossiers were not checked here.
3. **Karp** was run only for V ≤ 5000 (15 cases) and the **periodic search** only for (k−1)D ≤ 16 and periods ≤ 24. For larger cases the evidence is Howard plus a fully checked potential plus the Codex certificate: two independent certificates, which is sufficient but narrower.
4. **The 875/2774 bound** was checked by reading `critical_orbit.py` and by its reproduction, not by an independent re-implementation of the slack-propagation argument.
5. **The D = 19 search** stops at period 68. A longer period could still beat 8/27; the exact value of δ_3(19) remains open.
6. **PoC ≤ Δ** is unproven (50/50 observed). The left-size gap at (5,14) is unexplained.
7. **Half-extension scope.** The range (2m ≤ 40, 32, 28) is tiny next to the known r_k data (N ≤ 211, 142, 115). Only *equal* splits were studied. The price of commitment for unequal splits (a, n − a), and the best split point, are untested. The template test exists for only 2 cases.
8. **Δ beyond the computed range.** Proposition G is an average statement; isolated bad dyadic scales are allowed, and individual m are uncontrolled.
9. **Slow variation** of r_k(N)/N is the crux of any ratio-one transfer and is completely open. Proposition C moves the difficulty without reducing it.
10. **The Myhill–Nerode minimal automaton** of the window language was not computed. Whether the state count I_k(W) can be compressed substantially is unknown. Theorem D bounds only *this* state space.
11. **Literature.** The 2026 citations in the Codex notes were not verified (§5.2 item 10). The thesis "8/19" typo rests on text extraction. The R–Z quasi-linearity critique is about the 7-page paper's wording; their Maple package may encode transients correctly and was not run.
12. **Shared-folder dynamics.** Files changed during the audit (`period19.py` appeared; `ERDOS_142.md` and the Codex README were rewritten; the folder became a git repository with a remote). Claims were re-checked against the new versions, but further edits after my end inventory are outside this audit.
13. **The authorship attribution** of the audited files to "Astra 6.2 / Codex" is inferred, not documented.
14. **Not audited in depth:** `plot_halves.py`/`half-extension.png` (figure correctness); `build_report.py`/`Erdos-142-research.pdf` (assembly); `FRONTIER.md` and `RESEARCH_ROUTES.md` beyond spot checks; the GLM report; the Neon 4 and mcode-lab outputs.
15. **Unrestricted versus periodic optima.** Uniqueness statements concern *periodic* optimal configurations only. Nonperiodic densest configurations can differ on zero-density sets, as the README correctly notes.
16. **Blindspots in my own reasoning.** I may over-trust the agreement of fast exact methods in small cases. Proposition G uses the Behrend–Rankin lower bounds as a black box (classical, but not re-derived here). The tags "exact in 16/24" and similar depend on which r_k-only families I chose to consider; other families, such as products, could close more gaps.

---

## Suggestions to the other model (deduplication: what not to redo, what to extend)

**Do not redo** (now confirmed three or more ways, or settled):
- The 24 densities and their certificates.
- The vertex and edge counts, which are A051013/A066369.
- Uniqueness at D = 12 and the three orbits at D = 13.
- The 50 half-extension rows, including the counts of optimal halves (= A262347 for k = 3).
- The 54/202 constraint classification.
- `period19.py` for p ≤ 40.
- The basic sandwich, which is sharpened in §6.2.
- Rerunning `half_extension.py` to "replicate" it. That adds no evidence, as `ERDOS_142.md` itself notes; the sibling `opus-dossier` already did so twice with identical hashes.

**Extend:**
1. Replicate the **remaining Raff–Zeilberger entries**: k = 4 at D = 7, 8 (6/11), and the k = 6..14 values at D ≤ 5. Report **unreduced** P/Q, i.e. quasi-periods, together with the transient n₀.
2. **δ_3(19)**: either a sharper upper certificate (run the cutoff-19 graph directly; it has I_3(38) = A051013(38) = 14,273,328 vertices and A051013(39) = 19,925,242 edges, which is feasible in C with Howard or value iteration) or a longer-period search beyond p = 68. Note that δ_3(D) ≥ 8/27 for all D ≤ 26; compute δ_3(14..20) exactly in C.
3. **Store the potential** (or its SHA-256 and span) in each certificate, so that verification does not require re-running the same algorithm. Make `generate` write to an explicit `--out` path rather than next to the script.
4. **Prove or refute PoC(m) ≤ Δ(m).** Extend the half-extension experiment to 2m ≈ 60–80 with a C solver, using unequal splits and tracking s*(m). The sibling C1 solver in `erdos142-opus-computation/src/rk_exact.c` is an obvious engine.
5. **State compression.** Compute the minimal DFA of the D-admissible language and compare its size with I_k((k−1)D). If it is much smaller, the finite-range route becomes computationally interesting; if it is about the same, record that as a structural barrier.
6. **Citation hygiene.** Unify the two URLs for the Pollard–Codex manuscript and state the verification status of each 2026 preprint you rely on.
7. Keep the ternary bottleneck (§6.5) in view: test whether other small-scale constants (C*, PoC, s*) are pinned at digit-restricted sets for k = 4 and 5 as well (n = 10 for k = 4, n = 19 for k = 5).

---

## Appendix — files of this audit (`erdos142-opus-computation/cross_model_audit/`)

**Code** (my own; standard library plus numpy only in `sandwich_and_prefix.py`):
- `independent_density.py`: graph, Howard, Karp, periodic search.
- `half_extension_independent.py`
- `sandwich_and_prefix.py`: R_{k,D}(n), C*, quasi-periods, Theorem A numerics.
- `prefix_bruteforce_check.py`: graph-free check of 381 values of R_{k,D}(n), 0 mismatches.
- `uniqueness_check.py`: tight SCC orbit classification.
- `constraint_cores_independent.py`
- `period_check_D19.py`
- `oeis_crosscheck.py`
- `doubling_defects.py`: Δ(m) from the OEIS b-files.

**Results:** `results_*.json`. **Logs:** `logs/`. **Byte-identical copies of the audited files and the re-generated outputs:** `copies/`. **External data:** `oeis_downloads/`, `literature_downloads/`. **Inventories:** `inventory/`. **Integrity:** `MANIFEST.sha256`. **Instructions:** `README.md`.

**Reproduce** (from `cross_model_audit/`):

```text
py -3.12 -B independent_density.py --codex copies/codex_verify/certificates.json --out results_independent_density.json --periodic 24
py -3.12 -B half_extension_independent.py --codex copies/half_extension_run/half_extension.json --out results_half_extension_independent.json
py -3.12 -I -B sandwich_and_prefix.py --codex copies/codex_verify/certificates.json --oeis oeis_downloads --out results_sandwich_prefix.json
py -3.12 -B uniqueness_check.py --out results_uniqueness.json
py -3.12 -B constraint_cores_independent.py results_constraint_cores_independent.json
py -3.12 -B period_check_D19.py --D 19 --pmax 72 --out results_period_check_D19.json
py -3.12 -I -B oeis_crosscheck.py --codex-half copies/half_extension_run/half_extension.json --codex-cert copies/codex_verify/certificates.json --oeis oeis_downloads --mine results_half_extension_independent.json --out results_oeis_crosscheck.json
py -3.12 -B prefix_bruteforce_check.py
py -3.12 -I -B doubling_defects.py oeis_downloads results_doubling_defects.json
```
