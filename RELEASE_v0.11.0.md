# Erdős #142 Atlas v0.11.0 — proof-carrying release

**Erdős #142 remains open.** No asymptotic formula, order of magnitude, or exponent limit is proved. This release deepens the finite and formal frontier.

## Highlights

- **Core Lean `r_3` table to `N = 48`** in default CI, with native bitmask kernels and forward-checked soundness. General-`k` tables reach `r_4(0..30)`, `r_5(0..28)`, `r_6(0..32)`.
- **Kernel-checked LRAT/RUP soundness**: six live CaDiCaL replays, four deliberate tamper controls, and a zero-TCB `W(2;3) ≤ 9` certificate.
- **Roth escape at `D = 12`**: the period-177 word is bounded-difference free and **not** cyclic-free; `cap_3(Z_13)`, `Z_15`, `Z_17`, `Z_19` upper certificates and the exact `2/3363` margin.
- **Constant separation E10** kernel-checked: 555tery `2.219010` vs EHPS `2.220039`.
- **Lasserre-2 certificate export**, SAT LRAT bridge, and 54 SAT tests.
- **Multi-AI dossier**: Antigravity, DeepSeek and every lane are credited; the Pages site and dossier are rebuilt and link-checked.
- 143 lab tests, 26 site tests, 88 Lean build jobs; all green.

## What is in the release

| Asset | What it is |
|---|---|
| `E142-P1…pdf` … `E142-P5…pdf` | the five-paper suite (main white paper, methods/verification, navigator, atlas, risk register) |
| `ERDOS_142_ATLAS.zip` | the 10-format white-paper pack |
| `sha256sums` | checksums for the assets |

## Verification

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" build
python -m unittest discover -s lab\tests
python -m unittest discover -s lab\sat
python -m unittest discover -s site
python scripts\audit_build_standard.py
```

## Status and limits

- Exact cutoff ladder through `D = 51` (`β₃(39..51) = 3/13`); `D = 52` is open.
- `r₃(212) ∈ {43,44}` remains open.
- The `r_3(0..48)` table is finite; it is not an asymptotic.
- The Lean `Erdos142Patched` statement still carries the two open-problem `sorry`s.
- AI-assisted, not peer-reviewed.

**License:** repository Apache-2.0; OEIS data CC BY-SA 4.0, attributed and share-alike.
