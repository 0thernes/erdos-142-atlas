# Handoff, 2 December 2026 (US Pacific), Grok seat, t32u

Authorized by Alex (`pt32u`). The r₃(212) cube farm was not touched, waited on, or polled; a separate check collects it at 11:50 AM PST. Other seats' source files were not edited, except allowed dossier/coverage/index refresh. `lean/MaxCardBitmask.lean` and the other-lane `MaxCardBitFast*.lean` files were not edited. Erdős #142 remains open. No release was cut (VERSION is already 0.13.0; r₃(212) is still undecided, and a +1 CI table extension is not a release bar).

Times below are US Pacific.

## 1. Audit of main since `dba5d5b` (this lane's previous tip)

Fast-forward pulled 18 commits, `dba5d5b` → `8e2ede5` (VERSION 0.13.0). All are authored `0thernes <0_0@0thernes.art>`. Highlights, not claimed as this seat's work:

- `3bbd0e2` / `f5c6209` (v0.11.0): native-bitmask `MaxCardBitFast` proves `r 3 47 = 16` and `r 3 48 = 16` in default CI (measured 2.05 GiB / 34.4 s and 2.59 GiB / 38.7 s), plus general-k tables, LRAT/RUP soundness, Roth-escape / cap3 certificates, Lasserre2, SAT bridge, dossier aliases, site.
- `9b98dc2`: `MakerBreaker3AP`, `Order64Abelian`, `LeanLRAT`, `Order64LRAT`, `Lasserre2Cert` added to default CI.
- `2854e75` / `765792b` (v0.12.0) and `a13487c` / `7b3486c` / `8e2ede5` (v0.13.0): unconditional Lean P5.7 and `beta_3(1..18)` (OP42), `Order64AbelianExt`, neon4 v1.6.0 paper, P1–P5 Ed 3.5 built editions, live multi-AI site, manifests. `SYSTEM_DESIGN.md` was updated by that wave and was left alone here.

**CI status of that wave (queried 10:24–10:50 AM PST, 2 Dec 2026):** no GitHub Actions runs were visible for any commit after `4d21378` (09:12 AM PST), including the v0.12.0 and v0.13.0 tips `8e2ede5`. On the v0.11.0 wave, `grok-lean-core` and `grok-novelty-gate` were typically green; `grok-papers-check` failed repeatedly; the default `ci` workflow failed on `4d21378` at "Verify the committed white-paper edition" and "lab (ubuntu, python 3.12)" (cross-platform Lean jobs succeeded; attestation skipped). This is other-lane CI; it is recorded, not patched, in this pass. Handoff: the missing runs on v0.12.0/v0.13.0 and the red `grok-papers-check` / white-paper / lab jobs want a seat that owns those editions.

This lane's earlier `dba5d5b` had green `grok-papers-check`, `grok-novelty-gate`, and `pages`.

## 2. Core-Lean `r_3(49) = 16` in default CI, by a site-split

Other-lane `MaxCardBitFast` already covers `0 ≤ N ≤ 48` in default CI, well under 5 GiB. The List `noExt3` slice `GrokMaxCardBitmaskExt47` remains 8.86 GiB and stays out of CI.

A monolithic `noExtBit3` decide of `r 3 49 = 16` (Grok-owned `GrokMaxCardBitFast49`, reusing the public `MaxCardBitFast` API, not editing that engine) compiled locally at **5.22 GiB / 118.1 s**, just over the 5 GiB budget, so it was not hooked as one file.

The root call was split on the first two sites using `noExtBit3.eq_3` (one-layer unfolding only; `unfold noExtBit3` itself exploded past 8 GiB and was abandoned). Measurements of a fresh `lake build` of each slice (US Pacific, `LEAN_NUM_THREADS=1`):

| Target | Role | wall | peak RSS | Default CI |
|---|---|---:|---:|---|
| `GrokMaxCardBitFast49` (monolithic) | root `decide` | 118.1 s | 5.22 GiB | **no** |
| `GrokMaxCardBitFast49Eq` | `take0_eq_branches` | 1.2 s | 0.57 GiB | yes |
| `GrokMaxCardBitFast49Skip` | skip site 0 | 0.6 s | 0.53 GiB | yes |
| `GrokMaxCardBitFast49Take01` | take 0 then take 1 | 49.4 s | 2.55 GiB | yes |
| `GrokMaxCardBitFast49Take0Skip1` | take 0 then skip 1 | 64.6 s | 3.22 GiB | yes |
| `GrokMaxCardBitFast49` (assembler) | `root_eq_branches`, `r3_49`, `caps49_sound` | 0.9 s | 0.58 GiB | yes |

`r 3 49 = 16` is therefore a default-CI kernel theorem. `GrokMaxCardBitFast50..52` sources exist (50 and 52 plateaus; 51 is a cheap 17-element witness jump) but were **not** kernel-checked and are **not** CI targets; 50 is expected to need the same kind of split.

## 3. `r_3(212)` — still open; attempts summarized honestly

Nothing is claimed. Inventory row `R3_212` was refreshed:

- 30 Nov–1 Dec 2026: kissat and CaDiCaL UNKNOWN after a 14400 s limit on `r3_212_44.cnf`.
- 2 Dec 2026: kissat `--unsat` on `r3_212_44_sb.cnf` (endpoint units `x_1`, `x_212` from `r_3(211)=43` plus existing reflection SB) returned `s UNKNOWN` after 7193.15 s (started 06:20:47 PST, ended about 08:20 PST; RSS 54 MB). The incomplete DRAT was deleted, not archived.
- A 128-cube `march_cu` split of that SB instance is a tautological cover (`cover.cnf` is exactly the 128 negated cubes; `cake_lpr`: `s VERIFIED UNSAT` on `cover.lrat`). SHA-256: `cover.cnf=456d29cc72edcbd2d222e0084faec8c9bc90e15d022a0f070b9efea62334c005`, `cover.lrat=7f48538e814b24d604ecb38b0fd6b9f205c76ecba71f36ed5a515243f1ae4fe9`, `r3_212_44_sb.cnf=411c4be14ee53cd2343bba7c12998928d48d90b274b4d5578c11a85c64c958ef`, `march_cubes.icnf=353491fc3a08052d913e986454907d8d183a37d0e64eb3bfe3fbfb2046ed800f`.
- A time-boxed cube-and-conquer farm on those cubes (deadline 11:40 AM PST) was pending when this section was first written. Its outcome is in §7.

## 4. β₃ upper Lean schema

`GrokBeta3Upper.lean` (already hooked in `grok-dossier/lean-core/run.sh` and `lean-ci/run_all.sh`) proves `potential_telescopes` / `occupancy_of_potential` (axioms `propext`, `Quot.sound`). `Plateau_8_27` and `Plateau_3_13` remain uninhabited Props. T5.6 coverage now cites those identifiers and describes the schema. Other-lane Lean already has the exact two-sided ladder for `1 ≤ D ≤ 18`; the compact inhabitant for the period-27 / period-52 *uppers* is still a will.

## 5. Papers / site / coverage

Grok coverage (`coverage.tsv`, `COVERAGE.md`, regenerated `papers/suite/generated/lean_coverage.md`), `contributors.json`, inventory, and this handoff now say the default-CI exact table is `r_3(0..49)`, with `r_3(212)` open as above and the β₃ schema described. Other-lane P1–P5 Ed 3.5 / v0.13.0 site prose that still stops at `0..48` was **not** overwritten; that is a handoff for the edition-owning seat (a one-line ceiling bump after this commit).

## 6. Still open

- `r_3(N)` for `N ≥ 50` in default CI (split 50 the same way; 51 is a jump; 52 is a 17-plateau).
- A compact `PotentialCert` inhabitant for the β₃ period-27 / period-52 uppers.
- `r_3(212)` still in `{43,44}`.
- Other-lane CI: no visible Actions runs on `8e2ede5`; `grok-papers-check` / white-paper / lab failures on the v0.11.0 wave.
- Mathlib `maxCard` bridge across 4.33.1 vs 4.35.0 remains a will.
- #142 remains open.

## 7. Cube-and-conquer outcome (collected 12:00 PM PST, 2 Dec 2026)

The hybrid farm ended at 11:55:28 PST. Of 128 cubes, 7 (cubes 0–6) were attempted and each returned UNKNOWN at the 9,567 s per-cube limit; the other 121 were skipped after the 11:40 AM PST deadline (about 929 s past). UNSAT 0, SAT 0, verified proofs 0. Parallel DRAT logging was not used because a 7-wide DRAT farm grew about 2.2 MB/s per job and was aborted at 09:00:19 PST to protect disk. `base_sha256` `411c4be14ee53cd2343bba7c12998928d48d90b274b4d5578c11a85c64c958ef`, `cubes_sha256` `353491fc3a08052d913e986454907d8d183a37d0e64eb3bfe3fbfb2046ed800f`. At 12:01 PM PST no kissat or CaDiCaL process was running, the work directory was empty, and no DRAT/LRAT file other than the 4,995-byte `cover.lrat` remained under the SAT notes (the 7.4 GB DRAT from the 2 h run was deleted earlier). `R3_212` stays **unchecked / open**. Receipts: `grok-dossier/lab/r3_212/cnc-20261202/`.

