# Novelty assessment

Following pass 4 of the playbook's review protocol ("assume it is already known, then try to find it"), every result is classified as **new as far as we can tell** (a logged search found nothing), **new only as computation or formalization** (the mathematics or the values are known; the certificate, extension or Lean proof is ours), **known / rediscovered**, or **unclear** (search too short). The searches covered OEIS (A003002–A003005, A051013, A262347, A304884, A334187), the Raff–Zeilberger tables, arXiv full-text search and Google Scholar-style web search, erdosproblems.com/142 and its forum, and the reference lists of the papers cited in §2, on 29–30 November 2026. They were not exhaustive; MathSciNet and zbMATH were **not** searched (no access).

| result | class | prior-art evidence |
|---|---|---|
| $\beta_3(D)=8/27$, $19\le D\le26$; drop at 19 | new as far as we can tell | RZ 2009 v2 stops at $D=17$; no later table found |
| exact $\beta_3(D)$, $27\le D\le51$; $\beta_3(52)$ interval | new as far as we can tell | as above |
| $\beta_3(18)=6/19$ | elementary extension and independent replay; no priority claim | Raff–Zeilberger give $\beta_3(17)=6/19$ [@raffzeilberger2009]. Monotonicity and the cyclic six-of-19 witness in Proposition 5.7 give the next equality. |
| $\beta_4(D)$ exact for $9\le D\le26$, including $16/39$ at 22, $11/27$ at 23–26, and escapes at 11–13 | 18 exact parameter entries beyond the printed table, priority unverified | Raff–Zeilberger’s printed table stops at $D=8$ |
| $\beta_5(6)=11/17$ | new only as computation | RZ stops at $D=5$ |
| $\beta_3(13..17)$, $\beta_4(7..8)$, $\beta_6(1..4)$ | **known** | RZ 2009 (E01) |
| $\mathrm{SA}_1=4N/7$ for $N\ge11$ | new as far as we can tell | Dash 2001 (thesis, as cited in `lab/astra_sa_blocks/`; not re-read) gives only an $N/2$ barrier for another hierarchy |
| PSD onset at 15 | new as far as we can tell | Burer–Vandenbussche 2006: numerics only |
| $U(N)<N/2$ for all $N\ge17$; limit $\le0.47450945$ | new as far as we can tell | no prior statement of SA round 2 on $H_3(N)$ found |
| $L_2$ certificates; numerical exactness $9\le n\le17$ | unclear | not searched beyond arXiv |
| Theorem 5.3 (sandwich) | unclear, likely folklore | elementary |
| Theorem 5.4 (certificate inequality) | new as a bookkeeping device | — |
| Theorem 5.5 (no power law) | unclear, likely folklore | two-line consequence of standard bounds |
| Prop. 5.8 and Cor. 5.9, including the fixed-index upper-density consequence from published bounds | derived, worldwide priority unverified | the Kelley–Meka and O’Bryant estimates suffice at $j\le4096$ [Analytic inputs, proof and Lean statement](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/fixed_index_density/README.md) |
| Prop. 5.15 (rounding identity) | no priority claim | rules out a nonvanishing rounding penalty for the leading objective only |
| Prop. 5.16 (opposite regime) | unclear, likely folklore | elementary |
| Thm 5.17(a) $s_3=\Theta(\sqrt N)$ | **known** (Csajbók–Nagy 2025); Lean formalization new | E05 |
| Thm 5.17(b) $k=4$ base-5 sandwich | unclear | short search only |
| Thm 5.18 (library bridge) | new as formalization; math trivial | — |
| Prop. 5.19 (tautology) | known (flagged publicly by Bloom) | X post 28 Nov 2026 |
| Prop. 5.21 (Heisenberg 32 vs 36, 28, 32) | unclear | $(\mathbb Z/4)^3=36$ is published; $H_4$ value not found |
| Prop. 5.22 (MB thresholds 5, 10) | unclear, folklore-level | tiny exact values not found tabulated |
| top-coefficient log-concavity failures, $N\le70$ | **data known** | derivable from A334187 rows $\le70$ (E16); the observation itself was not found stated |
| rows $71\le N\le84$ | new only as computation | beyond A334187 |
| $I_3(N)$ to 60, $\operatorname{cap}_3(\mathbb Z_n)$, max-set counts, $r_3(N)$ | **known** | A051013, A304884, A262347, A003002 (E02–E04) |
| $r_3(212)\in\{43,44\}$ | **known** | Ergezer 2026 |
| Behrend vs Salem–Spencer crossover at $N=27^{11}$ | new only as computation | elementary once set up |
| 312 DRAT proofs for finite $r_k$ | new only as infrastructure | values known |

**Summary.** The documented contributions are finite exact values in a bounded-difference model, certificates for specified relaxations, and formal-methods infrastructure. These do not establish an asymptotic equivalent for the unrestricted problem. Where the search was incomplete, priority remains unverified.
