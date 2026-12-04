# Novelty assessment

Following pass 4 of the playbook's review protocol ("assume it is already known, then try to find it"), every result is classified as **new as far as we can tell** (a logged search found nothing), **new only as computation or formalization** (the mathematics or the values are known; the certificate, extension or Lean proof is ours), **known / rediscovered**, or **unclear** (search too short). The searches covered OEIS (A003002–A003005, A051013, A262347, A304884, A334187), the Raff–Zeilberger tables, arXiv full-text search and Google Scholar-style web search, erdosproblems.com/142 and its forum, and the reference lists of the papers cited in §2, on 29–30 November 2026. They were not exhaustive; MathSciNet and zbMATH were **not** searched (no access).

| result | class | prior-art evidence |
|---|---|---|
| $\beta_3(D)=8/27$, $19\le D\le26$; drop at 19 | new as far as we can tell | RZ 2009 v2 stops at $D=17$; no later table found |
| exact $\beta_3(D)$, $27\le D\le84$ (closing $52\text{--}64$ at $14/65$, $65\text{--}68$ at $14/69$, $69\text{--}84$ at $1/5$) | new as far as we can tell | as above; **67 exact entries beyond RZ** ($18\le D\le84$) |
| $\beta_3(18)=6/19$ | elementary extension and independent replay; no priority claim | Raff–Zeilberger give $\beta_3(17)=6/19$ [@raffzeilberger2009]. Monotonicity and the cyclic six-of-19 witness in Proposition 5.7 give the next equality. |
| $\beta_4(D)$ exact for $9\le D\le34$, including $16/39$ at 22, $11/27$ at 23–26, $2/5$ at 27–34, and escapes at 11–13 | 26 exact parameter entries beyond the printed table, priority unverified | Raff–Zeilberger’s printed table stops at $D=8$ |
| $\beta_5(6)=11/17$, $\beta_5(7\text{--}24)=16/25$, and $5/9\le\beta_5(25\text{--}26)\le 3/5$ | 19 exact entries + tightened bracket, priority unverified | RZ stops at $D=5$; Halbeisen–Halbeisen 2005 gave the cyclic witnesses at periods 25 and 27 |
| $\beta_6(6\text{--}10)$ exact ($5/7, 28/41, 277/412, 75/112, 17/26$), Lean proof + Roth-escape gap for RZ's $\beta_6(5)=11/15$, cyclic ceiling $\sup_{P\ge8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3$, and $13/20\le\beta_6(11)\le 15/23$ | 5 new exact entries + Roth escapes & constructive ceiling, priority unverified | RZ prints through $D=5$ ($22/30=11/15$); total **117 additional exact $(k,D)$ entries** beyond RZ 2009 |
| $\beta_3(13\text{--}17)$, $\beta_4(7\text{--}8)$, $\beta_6(1\text{--}4)$ | **known** | RZ 2009 (E01) |
| $\mathrm{SA}_1=4N/7$ for $N\ge11$ | new as far as we can tell | Dash 2001 (thesis, as cited in `lab/astra_sa_blocks/`; not re-read) gives only an $N/2$ barrier for another hierarchy |
| PSD onset at 15 | new as far as we can tell | Burer–Vandenbussche 2006: numerics only |
| $U(N)<N/2$ if and only if $N\ge17$; **exact zero-gap $\lim U(N)/N = 6/13$** (two independent Lean proofs); Rook-Placement SA ($\mathrm{SA}_2(H_4)\to 21/34$, $\mathrm{SA}_2(H_5)\to 52/73$, strict $\mathrm{SA}_3(H_3)\in[8/21, 8/19]<6/13$); all-round $\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N$ | new as far as we can tell | no prior exact 2D multiplicative Følner limits or Rook-Placement SA hierarchy theorems on $H_k(N)$ found |
| SoS / Lasserre frontier: strict $L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})$ (`Lasserre3CyclicSOS`, Rust to $p=23,29$), unconditional $L_2(H_3(N))\ge N^{2/3}/2$, cyclic $p=41$ prime gap, interval $L_2<0.400$ (`lab/neon_spectral_sos/`) | new as far as we can tell (priority unverified) | not searched beyond arXiv; `L_2(n)=r_3(n)` for $9\le n\le17$ stays unclear |
| Theorem 5.3 (sandwich) | unclear, likely folklore | elementary |
| Theorem 5.4 (certificate inequality) | new as a bookkeeping device | — |
| Theorem 5.5 (no power law) | unclear, likely folklore | two-line consequence of standard bounds |
| Prop. 5.8 and Cor. 5.9, including the fixed-index upper-density consequence from published bounds | derived, worldwide priority unverified | the Kelley–Meka and O’Bryant estimates suffice at $j\le4096$ [Analytic inputs, proof and Lean statement](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/fixed_index_density/README.md) |
| Prop. 5.15 (rounding identity) | no priority claim | rules out a nonvanishing rounding penalty for the leading objective only |
| Prop. 5.16 (opposite regime) | unclear, likely folklore | elementary |
| Thm 5.17(a) $s_3=\Theta(\sqrt{N})$ | **known** (Csajbók–Nagy 2025); Lean formalization new | E05 |
| Thm 5.17(b)–(c) $k=4$ base-5 sandwich, $k\ge 4$ energy gap (`SaturationEnergyGap`), & prime-base sub-$N^{4/5}$ $s_5(43^t)\le 20^t$ (`PrimeBaseSaturation`) | priority unverified | short search only; no prior $k=5$ sub-$N^{4/5}$ saturation construction found |
| Thm 5.18 (library bridge) | new as formalization; math trivial | — |
| Prop. 5.19 (tautology) | known (flagged publicly by Bloom) | X post 28 November 2026 |
| Prop. 5.21 (all **11/11 order-64 abelian Lean** + 345 pure-RUP LRAT, $H_4=32$, infinite $(\mathbb{Z}/4\mathbb{Z})^n$ / $D_{2n}$ / $Q_{4n}$ laws, self-contained $\alpha_4(H_5)=42$, extraspecial 2-groups, order-16 & **51-group order-32 non-abelian atlas** $Q_{32}=8<9$) | priority unverified (algebraic dichotomies, $H_5=42$, & order-32 non-abelian splitting new as far as we can tell) | $(\mathbb{Z}/4\mathbb{Z})^3=36$ is published (Elsholtz–Pach); Edel–Landjev 2010 §4.1 left the affine 0-plane question on $\mathrm{AG}(3,5)$ open; 11/11 Lean formalization, $D_{2n}/Q_{4n}$ laws, and order-32 non-abelian splitting were not found in prior tables |
| Prop. 5.22 (MB thresholds: $k=3$ `5/10`, $k=4$ `13/17` all-$N$ Lean, $k=5$ exact $M_{\mathrm{MF}}(5)=28$ + $31\le M_{\mathrm{BF}}(5)\le37$) | $k=3,4$ folklore-level; all-$N$ Lean formalizations and $k=5$ exact $28$ new as far as we can tell | no prior exact $M_{\mathrm{MF}}(5)=28$ or Lean 4 Maker–Breaker $k$-AP proofs found |
| top-coefficient log-concavity failures, $N\le70$ | **data known** | derivable from A334187 rows $\le70$ (E16); the observation itself was not found stated |
| rows $71\le N\le100$ (OI24 closed) + new top-coefficient failure at $N=104$ ($\rho=0.9374$) | new only as computation | beyond A334187; triple/quadruple verified across C++20, Zig 0.17, Rust 1.94 |
| $I_3(N)$ to 60, $\operatorname{cap}_3(\mathbb{Z}_n)$, max-set counts, $r_3(N)$ | **known** | A051013, A304884, A262347, A003002 (E02–E04) |
| $r_3(212)\in\{43,44\}$ | **known** | Ergezer 2026 |
| Behrend versus Salem–Spencer crossover at $N=27^{11}$ | new only as computation | elementary once set up |
| 312 DRAT proofs for finite $r_k$ | new only as infrastructure | values known |

**Summary.** The documented contributions are finite exact values in a bounded-difference model, certificates for specified relaxations, and formal-methods infrastructure. These do not establish an asymptotic equivalent for the unrestricted problem. Where the search was incomplete, priority remains unverified.
