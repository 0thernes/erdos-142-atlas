AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, PL plateau certifier), 2026-11-30 PT.

# 27 · Independent check of the bounded-difference plateau β₃(D) = 8/27 for 19 ≤ D ≤ 26

This note is also the digest for `reconciled/PL_claims.csv`, `PL_gaps.csv`, `PL_conflicts.csv` and `PL_nulls.csv`. Those CSV files carry no banner, so the banner and author line above apply to them. Code and data are in `erdos142-opus-computation/plateau_d19/`. Paths are relative to the project root.

## 0. Verdict

**The claim holds: β₃(D) = 8/27 for every D with 19 ≤ D ≤ 26.** Label: `numerical`, exact, exhaustive over the D = 19 window graph. It is not `certificate-checked`, because one model wrote both the generator and the checker (§6). verify_status: confirmed, by an exact recomputation from pinned code of my own, run twice with byte-identical outputs.

- **Upper bound at D = 19.** My C generator built the window graph from the all-zero window.
  - It has 14,273,328 windows, equal to OEIS A051013(38), and 19,925,242 transitions, equal to A051013(39).
  - Longest-path relaxation with integer weights 27·b − 8 reached a fixpoint in 136 synchronous rounds.
  - A separate Python checker rebuilt the graph from character strings. It found 0 violations of h[v] ≥ h[u] + 27·b − 8 on all 19,925,242 edges.
  - The potential has h = 0 at the zero window and max h = 104. So every word of length L with no 3-AP of step ≤ 19 has at most (8L + 104)/27 ones.
- **Lower bound for every D ≤ 26.** Neon 4's word `000001011010001000010000011` has density exactly 8/27. Its cyclic extension contains no 3-AP of step 1..26, and the smallest step that gives a 3-AP is 27.
- **Monotonicity** closes the interval: β₃(26) ≤ β₃(D) ≤ β₃(19) for 19 ≤ D ≤ 26.
- **Superseded interval.** The Codex/C2 interval [8/27, 875/2774] was correct but not sharp; it is superseded. Codex's slack argument for 875/2774 stays unchecked (V53) and no longer matters for the value.
- **Left end.** The plateau starts exactly at D = 19. At D = 18 my generator refuted 8/27 with an explicit word of period 19 and density 6/19, which is consistent with C16 (6/19 for D = 13..18).
- **Right end (not settled here).** Whether β₃(27) < 8/27 rests on Astra's unchecked bounds: 517/1746 in C16, later 25/86 (DL-C-001). Doing D = 27 the same way needs A051013(54) = 2,353,123,228 windows, about 17.5 GiB for the window keys alone, so I skipped it (§7).
- **Scope.** This is a bounded-difference variant. It is not progress on the asymptotic formula of Erdős #142 (§1).

## 1. Statement and scope (00 §(a) fidelity)

- **Definition (as assigned).** For D ≥ 1, β₃(D) is the lim sup over L of M_D(L)/L.
  - M_D(L) is the largest number of 1s in a binary word of length L with no three 1s at positions x, x+d, x+2d for any 1 ≤ d ≤ D.
  - C2 and 91 write this as δ₃(D); Codex and Raff–Zeilberger write α_{3,D}.
- **Window graph.**
  - Vertices are the binary windows of length 2D that contain no such pattern.
  - An edge appends one bit, and appending 1 is allowed iff no d ≤ D has the positions at distance d and 2d before it both occupied.
  - The weight of an edge is the appended bit.
  - β₃(D) is the maximum cycle mean of this graph, and β₃ is non-increasing in D.
- **Traps checked (00 §(a)).** k = 3 only. The ground set is binary words (subsets of ℤ), and only steps 1..D are forbidden. The quantity is a density, not a size. The answer is an exact value, not an asymptotic formula.
- **Link to #142.** The only proved link is C2's sandwich, max_M r₃(M)/(M+D) ≤ β₃(D) ≤ r₃(2D+1)/(2D+1) (91 SP-13). The plateau says nothing directly about the asymptotic of r₃(N) (PL-G-014).

## 2. Inputs read, not run, and whose code is whose

I read these files as data. I did not run any of them.

| File | Owner, per the evidence | What it does | SHA-256 (working tree) |
|---|---|---|---|
| `erdos142-codex-computation/finite_range.py` | Codex lane (later the Astra 6.2 seat, per X_codex) | Bitmask window graph built by BFS from 0; density found by normalized value iteration with repeat detection; forward potential with max(0,·); a checker that grows strings; cases go only to k = 3, D ≤ 13 | `c1c95374…2a90` |
| `period19.py` (root) | Codex lane | Best periodic word of period ≤ 40 at D = 19, via `half_extension`; result 8/27 at period 27 | `823b34d6…6f25` |
| `neon4-dossier/rust/beta_exact.rs` | Neon 4 (Gemini) | Lexicographic DFS over windows; 18-bit bucket index; Howard policy iteration (f64 bias), then an exact i64 backward Bellman–Ford, updated in place | `54162acb…bcb6` |
| `neon4-dossier/rust/verify_beta_independent.rs` | Neon 4 | Opposite bit order; HashMap BFS from 0; synchronous forward relaxation with max(0,·); edge audit; `--expect-fail` negative mode | `c68ab867…f003` |
| `neon4-dossier/lab/results/beta_exact_rust.jsonl` | Neon 4 output | D = 19 row: V, E, 8/27, the word, first step 27, `cert_iters` 97, `prefix_excess_h0` 104. The k = 3 rows stop at D = 19 | `896a1dae…` (CRLF); LF-normalized `8858a6ce…a83c`, which equals the blob at commit e8e976c (00:05 PT); D = 19 row `8f473b08…7ba4` |
| `neon4-dossier/lab/results/verify_beta_independent.log` | Neon 4 output | D = 19: CERT PASS, `fwd_iters` 136, `prefix_excess` 104. 29/98 is rejected because it does not converge in 300 iterations | — |
| `lab/neon_plateau_replay/` (README.md, audit.cpp, replay.py, transcript.txt) | In the GLM repository, commit 0bdf2c9 (00:19 PT). The README names no author. BOUND_ZOO ASB09/B052, CHANGELOG and X_glm call it an Astra C++ replay; the task text calls it GLM's (PL-X-004) | Backward synchronous relaxation with max(0,·) in int16: 129 rounds, h(0) = 104, then a check of every edge; 702 start/step word tests; Neon's record is read from the pinned git blob | audit.cpp `171047e5…a844`; replay.py `6d45438e…66c4` |

What reading showed:
- The four earlier window-graph programs (`finite_range.py`, Neon's two, `audit.cpp`) use the same transition rule: bits d−1 and 2d−1 of the window, mirrored in Neon's verifier, which reverses the bit order. `period19.py` searches periodic words directly and covers only periods ≤ 40.
- Neon's two programs have the same author.
- The replay takes Neon's word from Neon's record, so its lower-bound check is not independent of Neon. The check is trivial, so this matters little.
- What the replay's README describes matches its code: every edge is checked, and the word is checked through step 26.

## 3. My implementation

| File | Language | Method |
|---|---|---|
| `plateau_gen.c` | C11, gcc -O2 | BFS from the zero window with an open-addressing hash set → sorted uint64 keys → for each window, the indices of its at most two predecessors (the edge count is recomputed from these lists and must equal the BFS count) → synchronous forward relaxation h_{t+1}[v] = max(h_t[v], h_t[u] + 27b − 8) from h = 0 until a round changes nothing. The limit is \|V\| + 1 rounds by default; a smaller cap is allowed for negative tests. Without a fixpoint, it extracts a cycle from the last-improvement pointers and computes its weight exactly. It then re-checks every edge internally |
| `plateau_check.py` | Python 3.12, standard library only | Shares no code with the generator. Windows are 38-character strings, oldest first. Its own DFS enumerates the 3-AP-free strings in lexicographic order. The appended-1 test adds two aligned '0'/'1' strings as decimal numerals and looks for a digit 2. Successors are w[1:]+b, found by bisection; then the inequality is checked. It compares \|V\| and \|E\| with the b-file and its key list with the generator's by SHA-256. It also checks the witness words as closed walks against h, runs a perturbation test, checks periodic words (modular scan and unrolled scan) and verifies the generator's refutation cycles |
| `run_pipeline.py` | Python 3.12 | Compile; D = 19 at 8/27; D = 12 at 56/177; D = 13 at 6/19; word checks; negative generator runs; deterministic gzip (level 9, mtime 0) |

**Independence.**
- The checker differs from the generator in:
  - language;
  - representation (strings, not bitmasks);
  - the transition test (decimal digits, not masks);
  - enumeration (string DFS, not BFS plus sort).
- It shares no code with any earlier program.
- It is not blind: I read Neon's and the replay's numbers (V, E, 104, 136/129) before writing it (PL-G-006).

## 4. Results

All values come from `erdos142-opus-computation/plateau_d19/out/run1/`, written `out/run1/` from here on; `out/run2/` is byte-identical (§8). Bare script names (`plateau_gen.c`, `plateau_check.py`, `run_pipeline.py`) also refer to that folder.

| Run | V | E | Rounds | Fixpoint | h(zero) | max h | Checker | OEIS A051013 |
|---|---|---|---|---|---|---|---|---|
| D = 19, 8/27 | 14,273,328 | 19,925,242 | 136 | yes | 0 | 104 | 0 violations, 0 missing successors; key-list SHA-256 `371c3221…be63` equals the generator's | a(38), a(39) equal |
| D = 12, 56/177 (sanity) | 96,847 | 140,840 | 260 | yes | 0 | 632 | pass | a(24), a(25) equal |
| D = 13, 6/19 (sanity) | 204,380 | 293,822 | 105 | yes | 0 | 68 | pass | a(26), a(27) equal |
| D = 19, 29/98 (negative; 29/98 = 8/27 − 1/2646) | 14,273,328 | 19,925,242 | cap 1,000 | no | — | — | the pointer cycle `101100001101100000000000001` (27 symbols, 8 ones, weight +1) is admissible and has density 8/27 > 29/98, so 29/98 is refuted | — |
| D = 18, 8/27 (negative) | 7,207,773 | 10,159,163 | cap 1,000 | no | — | — | the pointer cycle `0110001101000000001` (19 symbols, 6 ones, weight +10) is admissible at D = 18, so 8/27 is not an upper bound at D = 18 | a(36), a(37) |

The D = 19 cycle in the 29/98 run is a rotation of the ternary word below. The constants 632 and 68 equal Neon's `prefix_excess_h0` at D = 12 and D = 13.

**Witness words** (`out/run1/words_maxstep26.json`; the walks are in `check_D19_p8_q27.json`):

| Word | Residues of the 1s | Density | 3-APs of step 1..26 (702 start/step pairs, two scans) | Smallest 3-AP step | As a closed walk in the D = 19 graph | Affine images a·C₃+b of C₃ = {0,1,3,4,9,10,12,13} | Two-of-three-lifts set |
|---|---|---|---|---|---|---|---|
| `000001011010001000010000011` (Neon 4) | 5, 7, 8, 10, 14, 19, 25, 26 | 8/27 | 0 | 27 (start 5) | total weight 0; slack 0 on all 27 edges | 0 of 486 maps | yes |
| `110110000110110000000000000` (ternary, C₃) | 0, 1, 3, 4, 9, 10, 12, 13 | 8/27 | 0 | 27 | total weight 0; slack 0 on all 27 edges | 2: x↦x and x↦13−x | yes |

**Negative tests (each was shown to fail where it should; BS-B05, BS-B06).**
1. Perturbed certificate: lowering h by 1 at the head of the first tight edge (window index 1) gave 2 violations, so it was rejected.
2. Words that contain a 3-AP were all rejected:
   - `000001011110001000010000011` (a 1 added at residue 9);
   - `111` followed by 24 zeros;
   - ones at {0, 25, 26}, a step-1 progression that exists only through the wrap;
   - all ones.
3. Boundary control: ones at {0, 26, 52} with period 60 is rejected with maximum step 26 and accepted with maximum step 25.
4. The generator refuted 29/98 at D = 19 and 8/27 at D = 18 with explicit cycles, which the checker verified (table above).

**Comparison with the other models' numbers.**

| Quantity | Neon 4 (solver / verifier) | Replay in `lab/` (read, not run) | This note |
|---|---|---|---|
| V, E at D = 19 | 14,273,328 / 19,925,242 | 14,273,328 / 19,925,242 | same |
| Constant C* (largest weight 27·ones − 8·length of any walk) | 104 (backward h at zero; forward max h − h[0]) | h(0) = 104 (backward) | max h − h(zero) = 104 − 0 |
| Rounds | 97 (backward, in place) / 136 (forward, synchronous) | 129 (backward, synchronous) | 136 (forward, synchronous) |

The round counts differ because the relaxation schemes differ. The constant is the same quantity in all three, since a walk that starts anywhere can be replayed from the zero window with the same appended bits (PL-X-003).

## 5. The argument (paper proof, this dossier, unreviewed; the same steps as C2 §2)

1. **Windows are vertices.** Pad an admissible word (no 3-AP of step ≤ D) on the left with 2D zeros. Every window of 2D consecutive symbols is then 3-AP-free, because inside a window every step is ≤ D − 1. Every append is allowed, because the two earlier terms lie in the word or in the zero padding. So the padded word is a walk of length L from the zero window.
2. **Telescoping.** If h ≥ 0 and h[v] ≥ h[u] + q·b − p on every edge, summing along that walk gives q·ones − p·L ≤ max h − h(zero). With p/q = 8/27: M₁₉(L) ≤ ⌊(8L + 104)/27⌋.
3. **Lower bound.** Every rotation of the period-27 word is admissible for D ≤ 26, and each position is a 1 in exactly 8 of the 27 rotations. So some rotation has at least ⌈8L/27⌉ ones among its first L symbols.
4. **Monotonicity.** Forbidding more steps removes words, so M_{D+1}(L) ≤ M_D(L).
5. **Finite form of the plateau.** For 19 ≤ D ≤ 26 and every L ≥ 1, ⌈8L/27⌉ ≤ M_D(L) ≤ ⌊(8L + 104)/27⌋. For example, L = 1000 gives 297 ≤ M_D(1000) ≤ 300. So the lim sup is a limit, and it equals 8/27.
6. **Hand proof of the lower bound.** Both witnesses are two-of-three-lifts sets mod 27. Let d = 3^j·u with 3 ∤ u and j ≤ 2. Then x, x+d, x+2d agree mod 3^j and are the three distinct lifts mod 3^{j+1}. A two-of-three-lifts set misses one of them, so it avoids every step d ≢ 0 (mod 27). This is the digit argument of V51 and C2 for C₃, and of Astra's `lab/astra_step27/README.md` for the whole family. Here it is checked against Neon's word as well.

## 6. Label (task 5): `numerical`, not `certificate-checked`

- **Rule (00 §(a)).** `certificate-checked` needs an independent or verified checker; two programs that agree give `numerical`.
- **Why the checker is independent in code:**
  - different language and data model;
  - its own vertex enumeration and its own transition test;
  - no shared code;
  - its vertex set is tied to an outside definition, OEIS A051013 (3-AP-free subsets of [n]), at n = 38 and 39.
- **Why it is not independent in authorship.** The same model wrote both programs in the same session, after reading the target numbers. A shared misreading of the definition would hit both programs (PL-G-004, PL-G-006).
- **Applicable label:** *numerical, exact, exhaustive over the D = 19 window graph* (14,273,328 windows, 19,925,242 edges). The lower bound is also *numerical, exact* (702 start/step pairs per word) and has the hand proof of §5.6.
- **Upgrade path.** Another model or a human checks `erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz` with their own checker; the format is in that folder's README. Then the label becomes `certificate-checked`. The file is 1,556,102 bytes, SHA-256 `cfd0f479…9898`.
- **Neon's wording.** Neon's "dual-certified" (two programs by one author) maps to `numerical` in the same way (PL-X-008).

## 7. Optional task 6: β₃(27) ≤ 517/1746 by the same method

Not attempted.
- The D = 27 window graph has A051013(54) = 2,353,123,228 windows. Their uint64 keys alone take about 17.5 GiB, before edges and potentials, which is far over the 6 GB budget.
- Even D = 26 has A051013(52) = 1,278,115,032 windows, about 9.5 GiB of keys.
- The 517/1746 bound (and the later 25/86) remain Astra's computer-assisted claims, not checked by us (PL-G-002, PL-X-007).
- A route that fits: Astra's tight-core or marker potential, or state compression (91 SP-13 (b), (c)).

## 8. Run log (00 §(b))

- **Who:** claude-opus-5-5 (Claude Code CLI, workflow-2 subagent, role PL), on the user's machine.
- **Date:** 2026-11-30 PT (UTC−8).
  - b-file fetch: 04:11.
  - run1: 04:19:52–04:21:50.
  - run2: 04:22:27–04:24:26.
  - memory probe: about 04:26.
- **OS:** Windows 11 Pro Insider Preview 10.0.29704 (`Windows-11-10.0.29704-SP0`), AMD64.
- **Hardware:** Intel Core Ultra 9 275HX (24 cores, 24 logical processors), 48,557 MB RAM visible.
- **Budget check.**
  - Free physical memory before the runs: 15,508 MB.
  - Estimate before running: generator about 0.6–0.8 GB (keys 114 MB, hash table up to 268 MB, predecessor indices 114 MB, two int64 potential arrays 228 MB, pointers 57 MB); checker about 0.3 GB.
  - Measured peak working set, polled every 200 ms: generator 508 MB; checker 235 MB.
- **Compiler:** gcc 16.1.0 (MinGW-W64 x86_64-ucrt-posix-seh, built by Brecht Sanders, r2).
  - Flags: `-O2 -std=c11 -Wall -Wextra`, 0 warnings.
  - No `-march=native` or `-O3`, because of the AVX-spill warning for this machine.
- **Interpreter:** Python 3.12.10 (tags/v3.12.10:0cc8128, MSC v.1943, 64 bit), always run with `-I`. The scripts import only the standard library. `py -3.12 -m pip freeze` lists 113 packages, none imported; the SHA-256 of that listing is `8c2594b1ef67f2bbacc27701b2dd5f097a60240d8903837116d3bf6c7075d75c`.
- **Seeds:** none. Every algorithm is deterministic.
- **Scripts (SHA-256):**
  - `erdos142-opus-computation/plateau_d19/plateau_gen.c`: `440385fbca26a5e468e138ab8d77535a63125fa1e755c00ce5edd19b6770c357`
  - `.../plateau_check.py`: `a9ae298c53c7b852051fc89b875db818cff659259268fd741ed051b9c9ab590a`
  - `.../run_pipeline.py`: `d0dcd21e0871f2118bce5aa0f8024588f5255522d1bee7924a29073f13e7c0ce`
  - `.../README.md`, written after the runs: `fe506bbfd4da1d949d2abd414d9063a7464064aa3af5d088e6cd2e46ddebc0a2`
  - `.../MANIFEST.sha256` (40 lines, written last): `25970c5ebbe0f630e9575333bc3aa773cdbec4e6c7401a956d4704feee6af6d3`
- **Inputs:**
  - `erdos142-opus-computation/cross_model_audit/oeis_downloads/b051013.txt`: our copy from workflow 1, 933 bytes, SHA-256 `a604532bf118e62397ab8321d50d1d0eb3635b5d994597193d1711351485820d`.
    - Today I read https://oeis.org/A051013/b051013.txt read-only to standard output; it was not saved.
    - Result: HTTP 200, Content-Length 933, Last-Modified Tue, 29 Sep 2020 10:40:57 GMT, and the same SHA-256.
    - Rows used: a(24) = 96847, a(25) = 140840, a(26) = 204380, a(27) = 293822, a(36) = 7207773, a(37) = 10159163, a(38) = 14273328, a(39) = 19925242, a(52) = 1278115032, a(54) = 2353123228.
    - OEIS data is under CC BY-SA 4.0; A051013 is cited here.
  - Neon's record: as in §2. The driver normalizes CRLF to LF and asserts nothing about the CRLF copy.
- **Commands.** These were run from PowerShell with absolute paths. Here the project root is written as `.` and the session scratch directory as `<scratch>`.

  ```text
  py -3.12 -I erdos142-opus-computation/plateau_d19/run_pipeline.py --run run1 --scratch <scratch>
  py -3.12 -I erdos142-opus-computation/plateau_d19/run_pipeline.py --run run2 --scratch <scratch>
  ```

  The driver runs, in order:
  1. `gcc -O2 -std=c11 -Wall -Wextra -o <scratch>/runN/plateau_gen.exe plateau_gen.c`
  2. `plateau_gen.exe 19 8 27 <scratch>/runN/D19_p8_q27`
  3. Deterministic gzip of the raw h into `out/runN/h_D19_p8_q27.u8.gz`.
  4. `py -3.12 -I plateau_check.py cert --D 19 --p 8 --q 27 --h out/runN/h_D19_p8_q27.u8.gz --dtype u8 --bfile <b-file> --states-sha256 <generator key-list SHA-256> --witness 000001011010001000010000011 110110000110110000000000000 --perturb-test --out out/runN/check_D19_p8_q27.json`
  5. The same as steps 2–4 without witnesses or perturbation for `12 56 177` and `13 6 19`.
  6. `plateau_check.py words --word <both words> --maxstep 26 --structure`
  7. `plateau_gen.exe 19 29 98 … 1000` and `plateau_gen.exe 18 8 27 … 1000` (exit 3 expected).
  8. `plateau_check.py cycle` on each cycle file.

  Memory probe: `plateau_gen.exe 19 8 27 <scratch>/mem/d19` and the `cert` command above, polled by PowerShell.
- **Run time, run1 / run2:**
  - whole pipeline: 117.7 s / 118.7 s wall;
  - generator at D = 19: 6.63 s / 6.47 s (inside one run: BFS 1.22 s, sort and predecessors 1.32 s, 136 rounds 4.22 s);
  - checker at D = 19: 62.79 s / 63.37 s;
  - negative runs: 29.21 s / 29.69 s at D = 19 and 15.35 s / 15.45 s at D = 18;
  - every other step < 1 s.
- **Outputs.** `erdos142-opus-computation/plateau_d19/MANIFEST.sha256` lists all 40 files, sorted with relative paths. The key outputs:
  - `out/run1/h_D19_p8_q27.u8.gz`: 1,556,102 bytes, `cfd0f479ba8ddab2dfa16aa7522a67018ba31fe62ce365dc0f680ee92c8a9898`; its raw 14,273,328 bytes: `8819e2c0b2a8022d5ef6f3dd51eefb295817c5e2661921bd56b8a932a15172fa`;
  - `out/run1/check_D19_p8_q27.json`: `571b79405b651fb2ffe6c46a887eb33ee70b814e9a8f226617a53ad1ec177d93`;
  - `out/run1/gen_D19_p8_q27.json`: `328965b58e503f0498f75b7a2f198dbbbeb399994e1d438bf963848b8877b7e4`;
  - `out/run1/words_maxstep26.json`: `be1412396749b52d3dc994c05bcc164c20c1c7485f78740b59f793c7b9a9129d`;
  - D = 19 window keys as uint64 LE (scratch only; the generator and the checker computed them separately): `371c3221b9237dab75badf7b0f11d125f595797fda074c8dfee2a4840f44be63`.
- **Determinism (BS-B03).**
  - All 16 deterministic outputs (of 18 files per run) are byte-identical between run1 and run2.
  - `pipeline_summary.json` differs only in `run` and `generator_exe_sha256`.
  - The two compiled executables differ in 3 bytes, the PE link timestamp and checksum (PL-G-010).
  - Only the timings files differ otherwise.
  - The run1/run2 copies count as one piece of evidence (00 §(b)).
- **Clean-up.** The raw intermediate files (two 114 MB key lists per D = 19 run, raw h, executables) stayed in the session scratch directory. I deleted them after hashing.

## 9. Claims, falsifiers and the CSV files

| File | Rows |
|---|---|
| `reconciled/PL_claims.csv` | 25 (23 confirmed, 1 unverified, 1 not-checked) |
| `reconciled/PL_gaps.csv` | 18 (10 open, 7 accepted, 1 fixed): 7 gap, 5 issue, 3 concern, 1 problem, 1 hole, 1 blindspot |
| `reconciled/PL_conflicts.csv` | 8 (4 resolved, 1 open, 1 equivocation, 1 source-dependent, 1 moving-target) |
| `reconciled/PL_nulls.csv` | 13 |

**Falsifiers for the headline (BS-B42):**
- (i) A word with no 3-AP of step ≤ 19 and more than (8L + 104)/27 ones in some length L.
- (ii) An edge of the D = 19 window graph where the published h breaks h[v] ≥ h[u] + 27b − 8.
- (iii) \|V\| or \|E\| different from A051013(38) or A051013(39).
- (iv) A 3-AP of step ≤ 26 in the cyclic extension of `000001011010001000010000011`.

**Deviations from 00:**
- (1) The claim tag `documentary` is added, as the shared rules allow.
- (2) No SHA-256-sealed preregistration file was written. The hypothesis (8/27), the method and the stopping rule (a fixpoint, or \|V\| + 1 rounds) were fixed by the task text before any run, but not sealed (PL-G-011).

## Gaps, holes and blindspots

The IDs match `reconciled/PL_gaps.csv`.

- **PL-G-001 · gap.** No checker by a second author has verified the certificate, so the label stays `numerical` (§6). Next: another model or a human runs an own checker on `h_D19_p8_q27.u8.gz`.
- **PL-G-002 · gap.** The right end of the plateau is unsettled here. β₃(27) < 8/27 rests on Astra's 517/1746 and 25/86 (AS19, ASB10, DL-C-001), which we did not check.
- **PL-G-003 · problem.** D = 27 through the full window graph needs 2,353,123,228 windows (17.5 GiB of keys alone), beyond the 6 GB budget. Accepted for now.
- **PL-G-004 · concern.** Every implementation so far, including mine, uses the same automaton formulation, so a wrong definition would be common-mode. Mitigations:
  - the OEIS A051013 counts at n = 38 and 39, which are an outside definition;
  - the five-line argument in §5;
  - the D = 12 and D = 13 results reproduce published Raff–Zeilberger values.
- **PL-G-005 · hole.** The trust base has no formal verification: CPython (int, str, bisect, gzip), gcc 16.1.0 and the C runtime. Nothing checks the certificate in a kernel.
- **PL-G-006 · concern.** The computation was not blind. I read the target numbers (V, E, 104, 136, 129) before coding. The OEIS anchor and the negative tests limit the risk.
- **PL-G-007 · issue.** The working-tree copy of Neon's JSONL has CRLF endings (`896a1dae…`), while the pins use the LF blob (`8858a6ce…`). Hashing the working tree gives a false mismatch. Accepted; our driver normalizes.
- **PL-G-008 · issue.** It is unclear who wrote `lab/neon_plateau_replay/` (PL-X-004).
- **PL-G-009 · issue.** Neon's README and C16 say the Rust solver "solves" or "proves" β₃(19..26). The solver ran only up to D = 19; D = 20..26 follow from monotonicity plus the word. "Dual-certified" there means `numerical` under 00.
- **PL-G-010 · issue.** Builds are not byte-identical: the PE timestamp and checksum differ. Outputs are unaffected; `-Wl,--no-insert-timestamp` would fix it. Accepted.
- **PL-G-011 · gap.** There is no sealed preregistration for this computation (a deviation). Accepted.
- **PL-G-012 · blindspot.** The full set of optimal words at D = 19 is not classified here; Astra reports 81 orbits (AS18). We checked two witnesses only.
- **PL-G-013 · gap.** Codex's 875/2774 slack argument is still unchecked (V53). It no longer matters for the value.
- **PL-G-014 · concern.** Overreading risk: the plateau is a bounded-difference fact, linked to #142 only through C2's sandwich inequalities. Accepted as a labelling rule.
- **PL-G-015 · issue.** The negative runs used a 1,000-round cap instead of the formal \|V\| + 1 = 14,273,329. Their refutations rest on explicit cycles that the checker verified, so the cap does not weaken them. The formal criterion itself was never exercised at D = 19.
- **PL-G-016 · gap.** Novelty is unverified. One web search (3 queries, 2026-11-30) found no published β₃(D) for D ≥ 18. Raff–Zeilberger stop at D = 17, and the 2024 addendum at D = 13.
- **PL-G-017 · gap, fixed 2026-11-30.** "Neon's 8/27 not re-verified" was open in 90 C-31 and U-08, 91 SP-13 (a), X_neon N319, X_codex §7.13, XCA-G-003/-047/-068 and XG1-X-009. This note closes it (rows kept).
- **PL-G-018 · gap.** There is no replication on a different machine or OS (00 §(d) pass 7). Every run was on one Windows Insider build.

## Contradictions / disputed points

The IDs match `reconciled/PL_conflicts.csv`.

- **PL-X-001 · resolved. The exact value of β₃(D) for 19 ≤ D ≤ 26.**
  - Codex and C2 gave the interval [8/27, 875/2774], with the value undetermined (90 C-31 OPEN).
  - Neon 4 and the replay gave exactly 8/27.
  - Checking settles it at 8/27. The two sides never conflicted: the interval contains 8/27, but its upper end exceeds 8/27 by 1433/74898.
- **PL-X-002 · equivocation. The structure of the optimum.**
  - Neon N03 calls its witness "non-Cantor", with 0 affine equivalences to C₃.
  - Astra AS18 calls all 81 maximizing orbits "ternary".
  - Both are true. Neon's word has 0 affine images of C₃ (of 486 maps) and is a two-of-three-lifts set; "ternary" means the two-of-three-lifts family (3⁷ = 2187 sets), not the affine class of C₃.
- **PL-X-003 · resolved. Round counts and the constant.** The counts are 97, 129, 136 and 136, and the constant is 104 everywhere. Different relaxation schemes explain the counts, and the constant is one quantity, C*.
- **PL-X-004 · open. Authorship of `lab/neon_plateau_replay/`.**
  - The task text says GLM.
  - BOUND_ZOO ASB09/B052, CHANGELOG and X_glm say an Astra C++ replay committed in the GLM repository (0bdf2c9).
  - The README names no author.
  - The mathematics does not depend on this.
- **PL-X-005 · resolved. Two hashes for Neon's JSONL.** They differ only in line endings (PL-G-007).
- **PL-X-006 · resolved. Scope of the lower bound.** The Codex README states 8/27 for D = 19 only; C2/V51 state it for all D ≤ 26. Re-confirmed here: both witnesses avoid steps 1..26.
- **PL-X-007 · moving-target. The upper bound at D = 27.** C16 gives [2/7, 517/1746]; the post-snapshot DL-C-001 gives 25/86. Neither was checked here.
- **PL-X-008 · source-dependent. The label of the plateau result.**
  - Neon: "EXACT, dual-certified".
  - GLM and the replay: computer-assisted.
  - 00 §(a): `numerical` unless a checker by another author verifies a certificate.
  - We use `numerical` (exact), with glm_label `computer-assisted`.
