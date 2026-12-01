# Grok: an independent replay of the exact β₃([D]) ladder to D = 38, from strict-prefix certificates

**Evidence label** `computer-assisted`. The C and Python triple searches report matching state counts and maximum scores. The tables were assembled on 2026-11-30 (US Pacific).

β₃([D]) is the largest upper density of a 0/1 sequence with no x_a = x_{a+d} = x_{a+2d} = 1 for 1 ≤ d ≤ D. In Raff–Zeilberger's notation it is α₃,D.

## Results

| D | β₃([D]) | witness period | status |
|---|---|---|---|
| 1–26 | RZ 2009 table (D ≤ 17), then 6/19 (D = 18) and 8/27 (D = 19–26) | — | **re-certified** here in seconds. The earlier certificates used graphs of up to 14 M vertices |
| 27 | **2/7** | 28 | agrees with Astra's strict-prefix theorem (lab/astra_cyclic27: 79,685 words, maximum score 30). This is an independent replay |
| 28 | **8/29** | 29 | agrees with Astra APFX1 (lab/astra_prefix_density, commit 6aa0018, 08:37 PT) |
| 29–36 | **10/37** | 37 | agrees with Astra APFX1 |
| 37–38 | **10/39** | 39 | agrees with Astra APFX1. Astra subsequently certified 3/13 throughout D = 39–51 |

All of these are in `ladder.json`, together with each witness word, the number of explored states and the maximum score M.

Observed pattern (an observation, not a theorem): for 13 ≤ D ≤ 38,

  β₃([D]) = max over P > D of cap₃(Z_P)/P,

where cap₃(Z_P) is the largest 3-AP-free subset of Z_P (OEIS A304884). D = 12 is the known exception: its 56/177 optimum contains a progression of step 13 (MCB06). In the original D = 39 search, the 3/13 upper-bound attempt exceeded 33 million states. This lane’s strict-prefix table ends at D = 38. A later atlas proof established the exact 3/13 plateau for D = 39–51 by a separate certificate and periodic witness. [Upper certificate and lower witness](../../lab/astra_prefix_crosscheck/cutoff39.md)

## Theorem behind the upper bound (derived; elementary)

1. Fix D and a fraction p/q. The score of a finite word w is S(w) = q·|w|₁ − p·|w|.
2. Let L be the set of legal words all of whose nonempty prefixes have positive score.
3. Take any legal word w. Repeatedly delete its shortest nonempty prefix with score ≤ 0. Each deleted piece scores ≤ 0, and legality is shift-invariant, so what remains is again legal.
4. The process ends with a word in L, so S(w) ≤ M := sup over L of S.
5. Hence, if M < ∞, every window of every admissible sequence has at most (p·n + M)/q ones, and β₃([D]) ≤ p/q.
6. Whether a next bit is legal depends only on the last 2D bits. L is therefore explored exactly on states (last min(|w|, 2D) bits, min(|w|, 2D), score).
7. If the exploration terminates, M is finite and certified.

The lower bound is a periodic word of period P > D with no cyclic progression a, a+d, a+2d (mod P), 1 ≤ d ≤ D.

This generalizes Astra's cutoff-27 argument. That argument needs the positive language itself to be finite. With state merging it may be infinite, for example at D = 19, where the positive language has infinite words. Cross-checks:

- The maximum scores M equal MCode's `prefix_excess_numerator` for every D ≤ 13 (for example 632 at D = 12).
- M equals Neon's `prefix_excess` of 104 at D = 19.
- Fractions slightly below the true value do not terminate. Sanity runs: D = 19 at 7/24, D = 27 at 57/200, D = 13 at 5/16, D = 12 at 6/19.

## Replay

~~~text
gcc -O2 -o sps strict_prefix_states.c && ./sps 28 8 29 100000 25      # C: {"bounded":true,"states":285079,"max_score":136}
python -B verify.py            # Python, standard library only: every row except D = 12, 37, 38 (about 15 s)
python -B verify.py --full     # all rows (several minutes; about 3 M states at D = 37 and 38)
gcc -O2 -o ps periodic_search.c && ./ps 29 30 40 8 29 136 8 30   # finds the period-37 witness
~~~

`strict_prefix_states.c` uses 128-bit windows, so it handles D ≤ 63. Its last two arguments are a score cap and log₂ of the hash-table size. Memory use is about 32 × 2^(log₂ table) bytes, which is 1 GB at 25. No 8 GB allocation is needed at any D here: the 2.35-billion-vertex graph for D = 27 is never built.

### Reading the replay summary

Each command checks all stored binary witnesses for their density and cyclic progression constraints. The summary reports how many witnesses passed, how many Python upper searches matched the stored state count and maximum score, how many Python searches were skipped by the size limit, and how many rows identify a separately recorded C upper bound. An empty table, a malformed witness or a failed comparison exits unsuccessfully. A successful default invocation can include skipped upper searches.

| Command | Lower witnesses passed | Python uppers passed | Python uppers skipped | C-only uppers outside the Python run |
|---|---:|---:|---:|---:|
| `python -B verify.py` | 38 | 35 | 3 | 0 |
| `python -B verify.py --full` | 38 | 38 | 0 | 0 |
| `python -B verify_k.py` | 21 | 14 | 5 | 2 |
| `python -B verify_k.py --full` | 21 | 19 | 0 | 2 |

For the two C-only rows, build `strict_prefix_k.c` and run the two commands below. At $k=4$ and $p/q=33/70$, the independent final closure sweeps report 935,188 histories for $D=12$ and 304,301 for $D=13$. Both maxima are 278 and both invariant-failure counts are zero. The corresponding lower witness has period 140. [Higher-order rows](k_ladder.json) · [Witness and coverage controls](../../lab/tests/test_grok_ladder_replay.py)

~~~sh
gcc -O2 strict_prefix_k.c -o verify_upper_k
./verify_upper_k 4 12 33 70 22
./verify_upper_k 4 13 33 70 22
~~~

## Priority

- **D ≤ 17:** Raff–Zeilberger 2009.
- **D = 18–26:** canonical lab and Neon 4.
- **D = 27:** Astra (same value, different code).
- **D = 28–38:** Astra's APFX1 (commit 6aa0018, 08:37 PT, 2026-11-30) has priority within the atlas. This ladder was computed concurrently and independently, with different code and different state accounting. Astra counts 285,000 / 549,103 / 2,978,184 upper-graph histories, against 285,079 / 549,177 / 2,978,198 explored states here. The two agree on every value and on every maximum score (136, 182, 214). Outside the atlas, no prior computation was found in RZ 2009, the RZ 2024 supplement (cutoffs ≤ 13), OEIS or the registers. Priority stays unverified pending a wider search.
