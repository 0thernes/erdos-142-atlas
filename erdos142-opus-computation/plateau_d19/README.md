AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, PL plateau certifier), 2026-11-30 PT.

# plateau_d19: upper-bound certificate for β₃(19) ≤ 8/27

This folder holds the code and data behind note
`research_notes/Erdős 142 Opus research dossier/27_neon_plateau_certificate.md`, which has the
full write-up, run log, gaps and conflicts. It is a bounded-difference variant, not Erdős #142 itself.

**Result.** With the window graph for cutoff D = 19 (14,273,328 windows = OEIS A051013(38);
19,925,242 transitions = A051013(39)), the integer potential `h` in
`erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz` satisfies `h[v] >= h[u] + 27*b - 8` on every transition, with `max h = 104` and `h` = 0 at the
all-zero window. Hence every word with no 3-AP of step ≤ 19 has at most (8L + 104)/27 ones in
length L, so β₃(19) ≤ 8/27. Neon 4's period-27 word reaches 8/27 and has no 3-AP of step ≤ 26,
so β₃(D) = 8/27 for 19 ≤ D ≤ 26.

**Label.** numerical, exact, exhaustive over the D = 19 window graph. Not `certificate-checked`:
the generator and the checker were written by the same model in the same session (note 27 §6).

## Certificate format

`h_D19_p8_q27.u8.gz` is a gzip stream (no file name, mtime 0) of 14,273,328 unsigned bytes.

- A window is the string of the last 38 symbols, oldest first. Its key is that string read as a
  binary numeral. The vertex set is every 38-symbol string with no three 1s at positions
  x, x+d, x+2d. Byte j is h at the window with the j-th smallest key (byte 0: the all-zero window).
- Appending b to window w gives w[1:] + b. Appending 1 is allowed iff no d in 1..19 has
  w[38-d] = w[38-2d] = '1' (0-based, oldest first). Appending 0 is always allowed.
- Validity: h[w[1:]+b] ≥ h[w] + 27·b − 8 for every window w and allowed b.

SHA-256 of the gzip file: `cfd0f479ba8ddab2dfa16aa7522a67018ba31fe62ce365dc0f680ee92c8a9898`.
SHA-256 of the 14,273,328 raw bytes: `8819e2c0b2a8022d5ef6f3dd51eefb295817c5e2661921bd56b8a932a15172fa`.
SHA-256 of the sorted keys as uint64 little-endian (not stored here; both programs compute it):
`371c3221b9237dab75badf7b0f11d125f595797fda074c8dfee2a4840f44be63`.

## Files

| File | Role |
|---|---|
| `plateau_gen.c` | C generator: BFS from the zero window, sorted keys, predecessor indices, synchronous longest-path relaxation from h = 0, fixpoint test, pointer-cycle refutation for capped runs |
| `plateau_check.py` | Python 3.12 checker (standard library only), no shared code: own enumeration of windows as strings, edges rebuilt from strings, inequality check, OEIS comparison, witness walks, perturbation test, periodic-word checks |
| `run_pipeline.py` | Driver: compile, generate, gzip, check, sanity runs (D = 12, 13), negative tests |
| `out/run1/`, `out/run2/` | Two full runs; every deterministic output is byte-identical between them |
| `MANIFEST.sha256` | SHA-256 of every file in this folder except itself |

## Reproduce

From the project root, with gcc (C11) and Python 3.12 on the path:

```text
py -3.12 -I erdos142-opus-computation/plateau_d19/run_pipeline.py --run run3 --scratch <scratch directory>
```

About 2 minutes and 0.5 GB peak memory on the machine in note 27. The scratch directory receives
the compiled generator and two 114 MB raw files per converged run.

Certificate check alone (about 65 s, 0.25 GB):

```text
py -3.12 -I erdos142-opus-computation/plateau_d19/plateau_check.py cert --D 19 --p 8 --q 27 --h erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz --dtype u8 --bfile erdos142-opus-computation/cross_model_audit/oeis_downloads/b051013.txt
```

An independent checker by another author can read the certificate format above and upgrade the
label to `certificate-checked`.
