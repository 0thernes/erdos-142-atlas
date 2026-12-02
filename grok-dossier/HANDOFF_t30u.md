# Handoff, 2 December 2026 (US Pacific), Grok seat, t30u

Authorized by Alex (`pt30u`). Other seats' source files were not edited, except
allowed dossier/coverage/index refresh. `lean/MaxCardBitmask.lean` was not
touched. Erdős #142 remains open. No release was cut (see below).

Times below are US Pacific.

## 1. Core-Lean `r_3(N)` table past `N = 44`, in default CI through 46

Another lane already landed `lean/MaxCardBitmask.lean` (v0.10.0, `1cff73c`)
proving `Erdos142Patched.r 3 N = A003002(N)` for every `0 ≤ N ≤ 44` in default
CI (~23 s, well under 5 GiB; an independent Grok remasure of a fresh
`lake build MaxCardBitmask` was 35.1 s / 1.84 GiB).  The Mathlib enumerator
`GrokMaxCardEnumTable16..24` remains 7.22–11.14 GiB per slice and stays out of
default CI.

This pass extends the *same* public API (`noExt3`, `CapsSound`,
`upper_of_noExt3`, `capsSound_append`, `witness_lower`, `r3_table_0_to_44`) in
new Grok-owned files, without editing `MaxCardBitmask.lean`.  Jump/plateau
lemmas were re-proved because they are `private` there; `CapsSound a003002`
was rebuilt from `r3_table_0_to_44`.

Per-n measurements of a fresh `lake build` (concrete caps literals, `unfold`
then `decide`, no `native_decide`):

| Target | N proved | wall | peak RSS | Default CI |
|---|---:|---:|---:|---|
| `GrokMaxCardBitmaskExt` | 45 | 11.5 s | 1.41 GiB | yes |
| `GrokMaxCardBitmaskExt46` | 46 | 31.6 s | 2.82 GiB | yes |
| `GrokMaxCardBitmaskExtTable` | master `0..46` (no new decide) | 1.7 s | 0.60 GiB | yes |
| `GrokMaxCardBitmaskExt47` | 47 | 137.7 s | 8.86 GiB | **no** |
| `GrokMaxCardBitmaskExt48..50` | sources only | — | not measured | no |

A combined 45-to-50 file in one compiler process peaked above 7 GiB (proof
terms accumulated) and was killed.  Splitting per `n` is what made 45–46
CI-eligible.  `N = 47` compiled but exceeded the 5 GiB budget.  48–50 source
files exist as a chain but were not kernel-checked after 47 exceeded budget.
A fast Python bitmask probe (not a kernel proof) confirmed plateaus/jumps
through `N = 67` (`n=67` plateau at 20, 28.5 s); Lean `List`-based `noExt3`
does not yet follow that far inside 5 GiB.

Hooks: `lean/lakefile.toml` `defaultTargets` and `.github/workflows/ci.yml`
`lake env leanchecker` for Ext, Ext46, and ExtTable only.  Raw measurements:
`grok-dossier/lean-coverage/GROK_MAXCARD_EXT_MEASUREMENTS.tsv`.

A Mathlib bridge from `Erdos142Patched.r` to `GrokMaxCardEnum.maxCard` was
not landed: the Mathlib stack is Lean 4.33.1 and the zero-Mathlib table is
Lean 4.35.0, so one kernel cannot import the other.  That remains a will.

## 2. β₃ upper bounds

No compact, decide-scale certificate for the period-27 (8/27, cutoff 19) or
period-52 (3/13, cutoff 39) uppers was found.  The published certificates
have 14,273,328 vertices (38-bit histories) and 11,481,450 positive-prefix
histories respectively; neither fits kernel `decide`.  `Cutoff19Plateau.Upper
19 104` remains an external-replay hypothesis.

`grok-dossier/lean-ci/proofs/GrokBeta3Upper.lean` records those claims as
uninhabited `Prop`s and *proves* the abstract potential-telescoping schema
(`potential_telescopes`, `occupancy_of_potential`; axioms `propext`,
`Quot.sound` only).  Hooked in `grok-dossier/lean-core/run.sh` (Lean 4.35.0,
Init only).  Lower words stay in `GrokBeta3.lean`.

## 3. SAT, `r_3(212)`

Still open (`R3_212` unchecked).  A strengthened CNF was generated from the
existing, regression-tested `gen_cnf.py` (not modified) by adding the
endpoint units `x_1` and `x_212`, which follow from `r_3(211)=43`.  Tight
(non-forced) sites are 2, 4, 209, 211; four cube CNFs on `(x_2,x_4)` were
prepared but not run in parallel with the main solver (RAM).

kissat  `--unsat --time=7200 --flushproof=1` on `r3_212_44_sb.cnf` was
started at 06:20:47 PST on 2 Dec 2026, writing a binary DRAT under
`/workspace/erdos142/notes/t30u-sat/` (outside the repo; not archived unless
the instance is decided).  A prior 4 h run on the unstrengthened formula
returned UNKNOWN without a proof.  This 2 h boxed attempt is also expected
to be inconclusive if it matches that behaviour; nothing is claimed until a
solver reports SAT or UNSAT and a checker accepts the trace.

## 4. Audit of commits since `9da98e5`

Ten commits from `9da98e5` to `4605a96` at the start of this pass, then two more other-lane commits (`f682663` primary-source verification of corrected bound rows, `f482d48` white-paper edition rebuild) landed on main during the pass (ff-only pulled). All `0thernes`. VERSION
already **0.10.0** with GitHub releases v0.9.0 and v0.10.0.  A v0.8.1 tag
would go backwards and was not used.  No v0.10.1 release was cut: 45–46 in
CI is a real extension of an already-shipped 0-to-44 CI table, and
`r_3(212)` was not decided.

Notable other-lane work (handoff, not edited):

- `1cff73c` / v0.10.0: `MaxCardBitmask` 0–44, SA2, SAT DRAT engine, coverage
  already claiming 0–44 in default CI.
- `7131105` / v0.9.0: large additions to Grok-owned `GrokProp58.lean`,
  `GrokProp516.lean`, `GrokThm513.lean` (other-lane formalization).  Grok did
  not rewrite those files.
- `1cff73c` also patched Grok-owned `scripts/local-sync.ps1` so
  `Start-Process` does not wildcard-resolve the Z: path (brackets) and so
  capture files go to `%TEMP%\erdos142-local-sync`.  The change is a genuine
  hang-guard fix and was left in place.  The bash twin `local-sync.sh` does
  not use `Start-Process` and did not need a matching patch.
- Terminology register, Sanders exponent / Bloom 2016, site and white-paper
  rebuilds (`fe0a738`, `d43bdba`, `db42c83`, `4605a96`): other lanes.

`check_numbers` exited 0 (34 fraction/decimal pairs, 0 wrong; 9 repository facts, 0 stale). `check_constants` exited 0. `lint_text --repo` still reports 11 findings, all in `grok-dossier/lean-ci/.lake/packages/` (vendored Batteries/Mathlib/etc.); not patched.  `SYSTEM_DESIGN.md` was not overwritten
(MiniMax / later lanes own the diagram); a short additive note pointing at
the Grok Ext 45–46 CI hook and the Ext47 8.86 GiB exclusion would keep the
map current.

## 5. Release policy

t22s8 / t30u: release only if the table lands in CI *as a new substantial
result* or `r_3(212)` is decided.  The 0-to-44 table is already in v0.10.0
CI.  This pass adds 45–46 to default CI and a β₃ potential schema, which is
progress but was not treated as enough for v0.10.1, and v0.8.1 is the wrong
number.  #142 stays open.

