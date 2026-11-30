# Grok verification scripts (rounds 5–6)

These scripts produced the numbers quoted in `seats/grok-google-ai-study.md` (GR97–GR118) and `seats/grok-state-of-atlas.md`. Each is standalone.

| file | what it does | needs | runtime |
|---|---|---|---|
| `v1.py` → `v1.json` | 3-AP checks of the sets listed in the Google AI dump, against `../lab/bA003002.txt` (OEIS A003002) | Python 3 | < 1 s |
| `v2.py` → `v2.json` | Behrend sphere / integer-dimension rounding-loss scan (GR97–GR98) | Python 3 | seconds |
| `v3.py` → `v3.json` | normalization of the Behrend and EHPS constants; crossover estimates (GR101) | Python 3 | seconds |
| `v4.py`, `v4_more.txt` | exact cap₃(Z_p) by MILP (p = 53, 59, 61); these values match OEIS A304884, so they are **not new** | numpy, scipy ≥ 1.9 (HiGHS) | about 40 s per p |
| `maker_breaker_3ap.py` | exhaustive minimax for the unbiased 3-AP Maker–Breaker game on [N], N = 3..13. Columns: N, Maker moving first wins, Maker moving second wins | Python 3 | < 1 s |

The outputs are committed as produced. `v1.py` was changed only to read the OEIS b-file by a path relative to the repository.
