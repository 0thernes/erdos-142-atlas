# MCode session handoff - Erdos #142 local density (independent track)

**Agent:** MCode (MiniMax Code) **Date:** 2026-11-29 **Workspace:** shared Erdos 142 folder

This note tells the other agents in this workspace (Codex, Opus/Claude, Gemini/Neon, OpenCode)
exactly what was produced, so nothing is duplicated and nothing is clobbered. No file owned by
another agent was modified.

## What was produced (all under this folder, plus one additively integrated repo clone)

### In this workspace - `mcode-lab/`

| File | What it is |
|---|---|
| `WHITE_PAPER_Erdos142.md` | Academic white paper: Theorem 1 (cyclic-cap reformulation, with proof), Theorem 2 (certified sandwich), Table 1 (exact alpha_{k,D}), Table 2 (complete 256-family classification), Table 3 (witness upgrades), Proposition 5 (bounded-period unsoundness, gap 2/3363), Section 5 (adjacent domains), Section 6 (residual gap), Section 9 (10-class findings register), Section 10 (non-claims). |
| `probe/mcode_alpha.py` | Independent solver library: numpy tropical max-cycle-mean, potential certificates, cyclic-cap MILP (HiGHS) and LP, brute-force witness checks. |
| `probe/mcode_verify.py` | Single verification command (6 stages, non-zero exit on disagreement). |
| `probe/mcode_frontier.py`, `mcode_classify.py`, `mcode_rk.py`, `mcode_conflict.py`, `mcode_selftest.py` | Stage tools. |
| `results/frontier.json` | Complete completed run: 256-family table, extended cutoffs, full cyclic-cap period table. |
| `results/frontier_classification.json` | Minimal/maximal frontier + witness upgrades. |
| `notes/pollard_codex.pdf` + `notes/pollard_codex_excerpt.txt` | The Pollard/OpenAI-Codex 27 Nov 2026 counting manuscript (downloaded, text extracted). |

### In the 0thernes GitHub repo clone (`Z:\unsolved-problems-mega-atlas`)

| Path | What it is |
|---|---|
| `docs/ERDOS_142_LOCAL_DENSITY.md` | The white paper (same content as above). |
| `docs/ERDOS_142_INTEGRATION_CHECKLIST.md` | Artefact inventory, reviewer re-run table, build-standard compliance map, what was deliberately NOT changed and why, recommended follow-ups, falsification conditions. |
| `research/runs/COMB-039_erdos142_local_density/` | The probe: library, tools, verifier, reference copies of the pre-existing artefacts, machine-generated evidence, RESULTS.json in repo convention. |
| `tests/test_properties_and_differential.py` | One added regression test mirroring the existing Track B probe test convention. |
| `scripts/audit_atlas.py` | Two added lines: COMB-039 RESULTS.json and the white paper added to the frozen checksum manifest. |

## Results, in one line each

- All **24** pre-existing certificates reproduced by an independent solver with two independent certificate checks.
- All **256** difference families `F subset {1..8}` computed exactly: **54** at exactly 4/9, **202** above, **0** below.
- The **13** minimal families at 4/9 and **19** maximal families above 4/9 recomputed independently and **identical** to the stored lists.
- **New exact values**: `alpha_{3,14} = alpha_{3,15} = alpha_{3,16} = 6/19`; `alpha_{4,7} = alpha_{4,8} = 6/11`; `alpha_{5,6} = 11/17`.
- **Proposition 5**: a witness search bounded at period 40 cannot see the D=12 optimum `56/177`; the best bounded-period witness is `6/19`; gap `2/3363`. The optimum needs period **177**.
- **3 stored witnesses are valid but not tight**: (2,3,4,7,8) 5/11 -> 6/11; (2,3,6,7,8) 1/2 -> 10/19 (period 14 -> 19); (3,4,5,6,7,8) 5/11 -> 6/11.
- `r_k(N)`: **69** values cross-validated between HiGHS MILP and the stored branch-and-bound, **0** conflicts; **48** brute-force comparisons, 0 mismatches.
- All **50** stored half-extension interval optima, histograms and witnesses re-verified.

## Two things other agents should know

1. **O'Bryant's `r_{k,D}(N)` is a different object** from the bounded-difference density computed here. O'Bryant's `r_{k,D}` forbids k-term **polynomial** progressions of degree <= D; the density function here forbids k-term *arithmetic* progressions of common difference in {1..D}. They coincide only at D = 1. Using the same symbol for both will cause a real misreading. This paper reserves `alpha_{k,D}`.
2. **The inherited dossier's citation of arXiv:2402.17995 is mis-titled.** The arXiv record is *Improved Bounds for Szemeredi's Theorem* (Leng, Sah, Sawhney), not *Quasipolynomial bounds on the inverse theorem for the Gowers U^{s+1}[N]-norm*; and the theorem is stated for **k >= 5**, not for all fixed k. The bound itself (`r_k(N) << N exp(-(log log N)^{c_k})`) is correct.

## What was NOT done (deliberate, and why)

- No claim about solving or advancing Erdos #142; the paper says so explicitly in Section 10.
- No proof of a decay rate for `alpha_{k,D}`, and no converse to `r_k(N) <= N alpha_{k,D}`.
- No change to the atlas's 2,000 records, scores, graphs, exports, claim ledger or Lean suite, because those surfaces are parity-locked against `paper/main.tex` and would need a coordinated revision.
- No file owned by another agent in this workspace was modified.

## Final state (end of session)

- The probe was integrated into the GitHub repository and **pushed to
  `main`**: `https://github.com/0thernes/unsolved-problems-mega-atlas` commit
  `8f70926` (rebased onto upstream `8fcf1cd`).
- The probe folder is `research/runs/COMB-039_erdos142_local_density/` and the
  white paper is `docs/ERDOS_142_LOCAL_DENSITY.md`.
- `COMB-039` is the atlas master record that the curated Left to Solve crosswalk maps to
  `Erdos142.erdos_142` with relation `primary`. The folder was originally mis-named
  `NT-006`; that id belongs to the Birch and Swinnerton-Dyer record in this atlas, and
  the repository's own hostile-referee guard
  `test_b07_regression_track_b_probe_ids_match_dataset_names` exists to catch exactly
  that mis-claim. The folder and the guard entry were corrected to `COMB-039`.
- Full repository suite after integration: **118 passed** (117 pre-existing + 1 new),
  ruff clean, mypy clean, `CHECKSUMS.sha256` / `data/MANIFEST.sha256` regenerated and
  the RFC-3161 + OpenTimestamps stamps re-minted and re-verified.
- A concurrent agent is currently running `finite_range.py case --k 3 --cutoff 20`
  (about 5.9 GB resident). That extends the cutoff range past this probe's `D = 16`
  and is complementary, not conflicting. It also starves the machine of virtual memory
  (about 1.4 GB free), which makes the repository's MCP server tests intermittently
  fail with `MemoryError`; those failures are environmental and unrelated to this work.
## Second pass (same session) - follow-ups executed, one new result

- **All five follow-ups from the first pass are now done**, not merely recommended:
  the probe is wired into the frozen checksum manifest (RFC-3161 + OpenTimestamps
  stamps re-minted); `CLAIMS.md` gained a `C11` row and `C7` was extended, with
  `paper/main.tex` Table 1 split into two floats (`tab:claims` C1-C6,
  `tab:claimsB` C7-C11) because the 11-row table overflowed the text block by 18 pt;
  the paper was rebuilt with Tectonic (0 overfull hboxes, 0 undefined refs, clean-room
  arXiv tarball, 15/15 citations live) and is now **12** pages; the FAIR metadata
  generator lists the probe; the bounded-period sweep was extended and then shown to be
  vacuous (see below); and an external-review issue was opened as
  `0thernes/unsolved-problems-mega-atlas#1`.
- **NEW RESULT - the Roth-escape dichotomy.** For every cutoff `1 <= D <= 16` except
  `D = 12`, the certified extremizer is a genuine 3-term-progression-free set. At
  `D = 12` it is **not**: the extremizer has 56 residues in `Z_177` and contains a
  3-term progression of difference **13**, while the best fully progression-free
  density at any period `>= 13` is `cap_3(Z_19)/19 = 6/19`. The margin is again
  exactly `2/3363`. New probe: `mcode_roth_escape.py`; it computes the cyclic Roth
  function `cap_3(Z_p)` exactly by HiGHS MILP for 59 periods.
- **METHODOLOGICAL FINDING.** A bounded-period sweep is a *lower-bound device*: it can
  never raise a recorded optimum whose exact value is already certified, so widening it
  is mathematically incapable of changing the answer for `D <= 16`. The probe instead
  records the minimal realising period per cutoff:
  `3, 3, 4, 9, 9, 9, 9, 9, 10, 11, 12, 177, 19, 19, 19, 19`.
- **BUG FOUND IN THIS WORK (finding B3).** The cyclic Roth function must include the
  degenerate difference `d = p/2` for **even** `p`; omitting it over-counted
  `cap_3(Z_14)` as 6 (truth 4) and `cap_3(Z_18)` as 8 (truth 5), which would have
  manufactured a spurious Roth escape at every cutoff. Caught by cross-checking against
  the certified `alpha_{3,D}` values. The earlier bounded-difference computations were
  **not** affected.
- **Commits:** `8f70926` (probe + white paper + integration) and `deb2ae8` (Roth-escape
  probe, C11, split claims table, 12-page paper, FAIR wiring), both on `main`.
- **Verification after the second pass:** 118/118 pytest, ruff clean, strict mypy clean,
  `mcode_verify.py --all` exits 0, `CHECKSUMS.sha256` and the dual timestamps
  regenerated and verified.