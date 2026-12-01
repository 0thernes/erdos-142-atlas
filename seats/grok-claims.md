# Grok seat: falsifiable claims ledger

`CLAIMS.md` is generated from the registers by `scripts/make_standard_docs.py`, so this seat keeps its own claims here instead of editing it. Each row gives the claim, its evidential tag (K Lean kernel; C certificate checked by exact arithmetic; P paper proof; N numerical; R reported; X conjecture), what would falsify it, and the evidence. The full argument is in `grok-dossier/WHITE_PAPER.md` (edition 2.0, 30 Nov 2026, US Pacific). Edition 2.0 makes no claim about the asymptotics of $r_k(N)$: Erdős #142 is open.

| id | claim | tag | falsifier | evidence |
|---|---|---|---|---|
| GC01 | Independent replay: $\beta_3(D)$ for $D\le38$ agrees with Raff–Zeilberger ($D\le17$), Neon ($18$–$26$) and Astra ($27$–$38$) | C | a legal word beating any certified $(p/q,M_D)$ | `grok-dossier/beta_ladder/ladder.json`, `verify.py` (CI: grok-novelty-gate) |
| GC02 | Independent replay of $\beta_4(D)$ for $4\le D\le21$, $\beta_5(5),\beta_5(6)=11/17$, $\beta_6(4)$ | C | as GC01 | `grok-dossier/beta_ladder/k_ladder.json`, `verify_k.py` |
| GC03 | $U(N)<N/2$ for $N=17,20,\dots,25$ (second-round SA certificates); with Neon and Astra, $U(N)<N/2$ for every $N\ge17$; $\lim U(N)/N\le118697327/250000000<0.47478931$ | C + P | any certificate failing `verify_sa_round2_certs.py --require-below-half` | `grok-dossier/tsotchke-lab/sa_r2/`; GR171; AGRD1 |
| GC04 | Rounding the Behrend digit dimension costs at most $\ln2/(4(d^*-1/2))\sim0.1020/\sqrt{\ln N}$, so the "integer-dimension ripple" is false | P | an error in the identity $g(d^*+\delta)-g(d^*)=\ln2\,\delta^2/(d^*+\delta)$ | GR97, GR98; white paper Prop. 5.15 |
| GC05 | Sandwich $\max_n r_3(n)/(n+D)\le\beta_3(D)\le\min_{m\le2D+1}r_3(m)/m$; finite certificate inequality; no power law for $\beta_3$ | P | a counterexample at any $D$ | `grok-dossier/BETA_DECAY_GROK.md`; Thms 5.3–5.5 |
| GC06 | $r_3(N)/r_m(N)\to0$ for $m\ge65$ (Raghavan preprint), $m\ge513$ (Bloom–Sisask preprint), $m\ge4097$ (refereed Kelley–Meka) | P (conditional) | an error in a cited upper bound | `grok-dossier/R3_RJ_REMARK.md`; Prop. 5.8; GR187 |
| GC07 | Top coefficients of the 3-AP independence polynomial for $71\le N\le84$ and $N=86$; log-concavity fails at 74 and holds at the other rows | C (rows 76–86 single implementation) | a second counter disagreeing | `grok-dossier/tsotchke-lab/results/c_lc_*.out`; GR173; GR181 |
| GC08 | The Google AI transcript's 19 checkable errors (C1–C19) are as listed | R + P | a primary source supporting a "corrected" item | `seats/grok-corrections-for-google-ai-lane.md` |
| GC09 | Maker–Breaker 3-AP thresholds 5 (Maker first) and 10 (Maker second), replayed independently of Neon | C | a winning strategy below the threshold | GR175, GM01 |
| GC10 | Order-64 4-AP control: $(\mathbb Z/4)^3$ 36, $H_4$ 32, $(\mathbb Z/8)^2$ 28, $\mathbb Z_2\times\mathbb Z_4\times\mathbb Z_8$ 32, so "nilpotent is harder" depends on the control | C | a larger 4-AP-free set in any of these groups | GR178; `results/py_group_4ap.out` |
| GC11 | 27 errata (E01–E27) with the statuses given in the white paper's §8 | R | a listed error that is not one, or a "fixed" item still wrong | `grok-dossier/WHITE_PAPER.md` §8; GR119–GR123, GR181–GR192 |

Retracted or corrected Grok claims: OP01 (opposite regime, E19, GR184); GR171's original decimal (E24, AGRD1); Grok ledger GL05's (was RV05) "no source found" (E16, GR181); "first exact supersaturation data" in GR61 (GR123).
