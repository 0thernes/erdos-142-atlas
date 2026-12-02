# Theorems, lemmas and propositions

Each result carries a status line: **Status** (K, C, P, N, R, X as in the claims ledger), **Source** (who proved or computed it first) and **Evidence** (files). Proofs are given in full when they are short; otherwise a precise reference is given.

## Basic lemmas on bounded differences

**Lemma 5.1 (existence of $\beta_k(D)$).** For fixed $k,D$ the sequence $f_{k,D}$ is subadditive, $f_{k,D}(m+n)\le f_{k,D}(m)+f_{k,D}(n)$, hence $\beta_k(D)=\lim_n f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n$ exists.

*Proof.* A legal word of length $m+n$ splits into a legal prefix of length $m$ and a legal suffix of length $n$. Apply Fekete's lemma. $\square$

*Status:* P + K (both halves proved in Lean with Mathlib: `GrokStmt.f_subadditive`, `GrokStmt.tendsto_beta`, `grok-dossier/lean-ci/proofs/GrokStatements.lean`). *Source:* standard; Raff–Zeilberger [@raffzeilberger2009].

**Lemma 5.2 (strict-prefix reduction).** Fix $D$ and a rational target $p/q$. Give a word $w$ the score $\sigma(w)=q\cdot\#\{\text{ones of }w\}-p\cdot|w|$. Let $\mathcal P$ be the set of legal words all of whose nonempty prefixes have strictly positive score. If $\sigma(w)\le M$ for every $w\in\mathcal P$, then $\sigma(w)\le M$ for every legal word $w$, and so $q\,f_D(n)\le pn+M$ for all $n$ and $\beta_3(D)\le p/q$.

*Proof.* Let $w$ be legal. If $w\notin\mathcal P$ and $w$ is nonempty, let $u$ be its shortest nonempty prefix with $\sigma(u)\le0$ and write $w=uv$. Then $v$ is legal (a suffix of a legal word), $|v|<|w|$, and $\sigma(w)=\sigma(u)+\sigma(v)\le\sigma(v)$. Iterating ends at the empty word (score $0\le M$, since the empty word is vacuously in $\mathcal P$) or at a word of $\mathcal P$. $\square$

*Status:* P. *Source:* Astra (`lab/astra_prefix_density/README.md`, `lab/astra_cyclic27/`). The finite exploration of $\mathcal P$ through its last $2D$ bits is what makes the certificates at $D\ge27$ feasible: the full De Bruijn-type state graph at $D=19$ already has $14{,}273{,}328$ vertices and $19{,}925{,}242$ edges (Neon C16), whereas the strict-prefix graph at $D=27$ needs $79{,}685$ histories (`grok-dossier/beta_ladder/ladder.json`).

## The bridge between the D-flow and $r_3$

**Theorem 5.3 (sandwich).** For every $D\ge1$,
$$\max_{n\ge1}\frac{r_3(n)}{n+D}\;\le\;\beta_3(D)\;\le\;\min_{1\le m\le 2D+1}\frac{r_3(m)}{m}.$$

*Proof.* Lower bound: let $A\subseteq[n]$ be 3-AP-free with $|A|=r_3(n)$ and repeat the block "indicator of $A$, then $D$ zeros" with period $n+D$. Two ones in different blocks are more than $D$ apart, so a forbidden triple with step $d\le D$ lies in one block and hence in $A$, which is impossible. The word has density $r_3(n)/(n+D)$. This gives the bound for every $n$. For fixed $D$, Roth's theorem [@roth1953] gives $r_3(n)=o(n)$, so these ratios tend to zero. Their first value is positive, hence their maximum is attained among finitely many initial terms. Upper bound: a window of length $m\le2D+1$ in a legal word contains no 3-AP at all, since any 3-AP inside it has step $\le(m-1)/2\le D$; so it holds at most $r_3(m)$ ones. Tile a long word by such windows and use Lemma 5.1. $\square$

*Status:* The padding and finite-window bounds are proved in Lean for every $k\ge2$, conditional on the limiting density specification. For $k=3$ the admissibility predicates agree on every word of length at most $2(D+1)$. The first longer interval contains the triple $0,D+1,2(D+1)$. This threshold is sharp for agreement of predicates. Two different families of admissible sets can still have the same maximum size. For the originally tabulated windows, the comparison at $D=51$ gives $32/173\le3/13\le27/103$. Grok and Opus supplied the earlier finite comparisons. The hypotheses and proof are in `lean/CutoffWindow.lean`. The independent three-term formalization proves the pointwise bounds for each admissible $n$ and $m$ as `GrokStmt.thm5_3` in `grok-dossier/lean-ci/proofs/GrokSandwichLower.lean`.

**Theorem 5.4 (finite certificate inequality).** If Lemma 5.2 certifies $p/q$ at cutoff $D$ with maximal score $M_D$, then for all $n\ge1$
$$r_3(n)\le f_D(n)\le\Big\lfloor\frac{pn+M_D}{q}\Big\rfloor .$$

*Proof.* A 3-AP-free subset of $[n]$ is a legal word for every $D$, and Lemma 5.2 bounds its score by $M_D$. $\square$

Let $E(n)$ denote the minimum of these bounds over the 38 rows with $1\le D\le38$. A comparison with OEIS A003002 for $1\le n\le211$ gives equality at 29 values, the last at $n=44$. At $n=211$ it gives $E(211)=59$ and $r_3(211)=43$. *Evidence:* `grok-dossier/beta_decay_grok.py` and `grok-dossier/beta_ladder/ladder.json` (Grok seat).

**Corollary (strictness for every $n\ge45$).** Each of the 38 slopes is at least $10/39$. Each floor in the minimum therefore increases by at least $\lfloor211\cdot10/39\rfloor=54$ when $n$ increases by 211. Splitting a progression-free set into consecutive intervals gives $r_3(n+211)\le r_3(n)+43$. Since $E(n)\ge r_3(n)$, we obtain $E(n+211)-r_3(n+211)\ge11$ for every $n\ge0$. The finite comparison covers $45\le n\le210$. The value of $r_3(212)$ remains open.

*Evidence:* `lean/CertificateGap.lean` proves interval subadditivity for all $k\ge1$ and the per-row gap conditional on the certified slope, line bound, and 211-site bound. The finite input checks are in `lab/tests/test_certificate_gap.py`.

**Theorem 5.5 (no power law).** As $D\to\infty$, $\beta_3(D)=D^{-o(1)}$. Precisely, for large $D$,
$$c(\log D)^{1/9}\;\le\;\log\frac1{\beta_3(D)}\;\le\;C\sqrt{\log D}+\log2,$$
and with Raghavan's unrefereed bound the left side improves to $c(\log D)^{1/6-o(1)}$.

*Proof.* By Theorem 5.3 with $n=D$, $\beta_3(D)\ge r_3(D)/(2D)$, and Behrend's construction gives $r_3(D)/D\ge\exp(-C\sqrt{\log D})$ for large $D$ (any $C>2\sqrt{2\log2}$; Table B lists the sharper constants). By Theorem 5.3 with $m=2D+1$ and Bloom–Sisask [@bloomsisask2023b] (a preprint; with refereed Kelley–Meka the exponent is $1/12$), $\beta_3(D)\le r_3(2D+1)/(2D+1)\le\exp(-c(\log D)^{1/9})$. $\square$

*Consequence.* Any fit $\beta_3(D)\approx aD^{-\alpha}$ with $\alpha>0$ is asymptotically false regardless of its $R^2$. On the 13 drop points in $3\le D\le51$, least-squares fits of $\log(1/\beta)$ against $\sqrt{\log D}$, $\log D$, $(\log D)^{1/6}$ and $\log\log D$ have residual sums of squares $0.0292$, $0.0258$, $0.0366$, $0.0419$; the best power $(\log D)^g$ has $g=0.93$. Two-parameter fits on 13 points cannot separate these shapes; the ladder does not measure the decay exponent (`grok-dossier/BETA_DECAY_GROK.md`). *Status:* P + K for the qualitative statement: $\log\beta_3(D)/\log D\to0$ is `GrokStmt.thm5_5` (`grok-dossier/lean-ci/proofs/GrokThm55.lean`), which uses Theorem 5.3 at $n=D$ and Mathlib's Behrend bound $r_3(N)\ge N\exp(-4\sqrt{\log N})$. For $D\ge1$, `GrokStmt.beta_three_lower` proves $\beta_3(D)\ge\frac12\exp(-4\sqrt{\log D})$. Taking logarithms gives the displayed upper bound on $\log(1/\beta_3(D))$ with $C=4$. The growing lower bounds on this logarithm use the cited papers. *Source:* Grok seat. Probably folklore.

**Theorem 5.6 (certified ladder).** The values in Table 1 (§6) are exact, except where an interval is given. In particular $\beta_3(D)=8/27$ for $19\le D\le26$, $\beta_3(27)=2/7$, and $\beta_3(D)=3/13$ for $39\le D\le51$, while $14/65\le\beta_3(52)\le11/48<3/13$.

*Status:* C. *Sources:* $D\le17$ Raff–Zeilberger; $D=18$ follows from the Raff–Zeilberger values and the period-19 witness below; canonical lab and Neon independently replay it; $19\le D\le26$ Neon 4 (two Rust solvers), replayed by Astra in C++; $D=27$ Astra (two maximizing period-28 orbits); $28\le D\le51$ Astra; $D=52$ upper Neon (C37), lower Astra (`lab/atlas_review_20261130/cutoff52-witness.json`). The Grok seat independently replayed $D\le38$ (`grok-dossier/beta_ladder/`).

**Period 54 at the four-term cutoff 27.** Let $S\subseteq\mathbb Z/54\mathbb Z$ avoid four occupied positions $a,a+d,a+2d,a+3d$ for every $1\le d\le27$, with positions read modulo 54 even when they repeat. Then $|S|\le21$ (proof-checked). In each residue class modulo 3, write the positions as $r+3t$. The occupied indices $t\in\mathbb Z/18\mathbb Z$ avoid the nine steps $1\le e\le9$, since a progression there lifts to one of step $3e$ in $S$. Each class has at most seven occupied indices, giving $|S|\le3\cdot7$. Lean checks this argument in `Cutoff27Period54.period54_cap`. An independent enumeration tests all $\binom{18}{8}=43{,}758$ eight-element supports. An UNSAT certificate gives a further check on this 18-site subproblem.

The exact maximum on 54 sites at cutoff 27 is **18** (computer-assisted). A support of size 18 attains it, and a separate native search excludes size 19 after 2,594,451 nodes. An independent enumeration checks 88,452 pairs of coset supports and reaches the same conclusion. A larger support would contain a legal 19-element subset. This finite maximum concerns a single period. The unrestricted density still satisfies $2/5\le\beta_4(27)\le11/27$. The witness, search record and certificate are in `lab/cutoff27-period54/`.

**Proposition 5.7 (the $D=12$ Roth escape).** Say that a support $A\subseteq\mathbb Z/p\mathbb Z$ is *cyclically 3-AP-free* if no $a,a+d,a+2d$ all belong to $A$ for any nonzero residue $d$; this convention includes a step of order two at even $p$. The maximum of $|A|/p$ over all such supports with $p\ge13$ is $6/19$. This is smaller than $\beta_3(12)=56/177$ by $2/3363$. The maximizing period-177 word for cutoff 12 has a triple of step 13. For $1\le D\le16$, cutoff 12 is the only cutoff whose optimum is not attained by a legal periodic lift of a cyclically 3-AP-free support.

*Proof of the all-period comparison.* For $p>13$, the periodic lift of $A$ avoids all integer steps $1$ through $13$, since none is zero modulo $p$. Its density is at most the published cutoff-13 value $\beta_3(13)=6/19$ [@raffzeilberger2009]. At $p=13$, direct enumeration gives maximum cardinality $4$. At $p=19$, the six residues $\{0,2,3,7,8,10\}$ contain no cyclic triple and attain $6/19$. Every nonempty periodic lift contains integer triples of step $p$; the claim is not that any such lift avoids all integer 3-APs. The same period-19 support avoids every integer step through $18$, so monotonicity and the published $\beta_3(17)=6/19$ also prove $\beta_3(18)=6/19$.

*Evidence.* The explicit witness and small cyclic enumeration are directly replayable. The cutoff-12 optimum, witness, and remaining cutoffs in the comparison use the cited finite certificates, not the argument above alone. See MCode (BOUND_ZOO MCB06) and the frontier addendum for the independent cyclic check and the Lean conditional transfer. For four terms, Neon C39 records analogous escapes at $D=11$ ($27/56$, period 56) and $D=12,13$ ($33/70$, period 140).

## The ratio question

**Proposition 5.8.** Fix an integer $m\ge3$ and write $n=\lceil\log_2 m\rceil$. Suppose there are constants $\theta>0$ and $c>0$ and an eventually positive function $L(N)=(\log N)^{o(1)}$ such that $r_3(N)\le N\exp(-c(\log N)^\theta/L(N))$ for all sufficiently large $N$. If $1/n<\theta$, then $r_3(N)/r_m(N)\to0$. With $\theta=1/6$ (Raghavan, $L=(\log\log N)^{1/6}$) this holds for $m\ge65$; with $\theta=1/9$ (Bloom–Sisask) for $m\ge513$; with $\theta=1/12$ (Kelley–Meka) for $m\ge4097$.

*Proof.* Rankin–O'Bryant [@rankin1961; @obryant2011] give $r_m(N)\ge N\exp(-C_m(\log N)^{1/n})$ with $n=\lceil\log_2m\rceil$. Then $\log(r_3/r_m)\le -c(\log N)^\theta/L(N)+C_m(\log N)^{1/n}\to-\infty$ when $1/n<\theta$. For $\theta=1/t$ with $t$ a positive integer, this means $n\ge t+1$, i.e. $m\ge2^t+1$. $\square$

**Corollary 5.9.** Assuming Proposition 5.8, some fixed $j$ with $3\le j\le64$ has $\liminf_{N\to\infty}r_j(N)/r_{j+1}(N)=0$. For every $N\ge1$, the unconditional pointwise inequality is $\min_{3\le j\le64} r_j(N)/r_{j+1}(N)\le \bigl(r_3(N)/r_{65}(N)\bigr)^{1/62}$. An index attaining this minimum can depend on $N$.

*Proof.* $r_3/r_{65}=\prod_{j=3}^{64}r_j/r_{j+1}$ with every factor in $(0,1]$; if every factor had a positive liminf the product would too. Each of the 62 factors is at least their minimum. Multiplying these inequalities and taking the 62nd root gives the quantitative bound. $\square$

*Status:* P + K for the pointwise bound at every $N\ge1$ (`GrokStmt.cor5_9_pointwise`) and for the implication from Proposition 5.8 to the fixed-index liminf conclusion (`GrokStmt.cor5_9_of_prop5_8`, `grok-dossier/lean-ci/proofs/GrokCor59.lean`), while Proposition 5.8 itself is only stated in Lean; $m\ge65$ depends on Raghavan's unrefereed preprint and $m\ge513$ on Bloom–Sisask's arXiv note, which has no journal record either; refereed work alone (Kelley–Meka, FOCS 2023) gives $m\ge4097$ (E26). The asymptotic argument leaves the fixed index unidentified and gives small ratios along a subsequence. Convergence of the full sequence remains open. *Source:* first recorded in the atlas by `lab/RATIO_NOTE.md` and by an Opus Lean statement (`FV142V.weakRatio_4096`, a `sorry`); restated with exact inputs by the Grok seat (`grok-dossier/R3_RJ_REMARK.md`). *Priority:* no published statement found (search log in that file); likely folklore. A question to Raghavan was drafted but **not sent**.

**Quantitative form with published analytic inputs (derived).** There exist a fixed $j$ with $3\le j\le4096$ and a constant $d>0$ such that

$$
E_j=\{N\ge1:r_j(N)/r_{j+1}(N)\le\exp(-d(\log N)^{1/12})\},
\qquad \limsup_{M\to\infty}\frac{|E_j\cap[1,M]|}{M}\ge\frac{1}{4094}.
$$

*Proof.* Put $L=\log N$. The Kelley–Meka upper bound and O’Bryant’s lower construction give $r_3(N)\le N\exp(-cL^{1/12})$ and $r_{4097}(N)\ge N\exp(-CL^{1/13})$ for positive constants $c,C$ and all sufficiently large $N$. Since $CL^{1/13}\le(c/2)L^{1/12}$ eventually, the product of the 4,094 adjacent ratios from 3 through 4096 is at most $\exp(-(c/2)L^{1/12})$. At least one factor satisfies the defining inequality of $E_j$ with $d=c/8188$. The union of these 4,094 sets contains all sufficiently large lengths. Finite subadditivity of upper density gives one fixed set with upper density at least $1/4094$. Along it the adjacent ratio tends to zero, and positivity gives zero liminf for the same index.

*Formal scope (proof-checked).* `GrokStmt.fixed_index_4096_from_estimates` derives both conclusions from the two analytic estimates supplied as Lean hypotheses. The mathematical conclusion uses the published estimates. The identity of the index and convergence along all lengths remain open. [Analytic inputs, proof and Lean statement](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/fixed_index_density/README.md)

## Relaxation hierarchies on $H_3(N)$

**Theorem 5.10 (first-round Sherali–Adams).** $\mathrm{SA}_1(N)=4N/7$ for every $N\ge11$, and $\mathrm{SA}_1(10)=166/29$.

*Status:* C (15 exact rational primal/dual pairs plus a block-restriction argument, `lab/astra_sa_blocks/`, re-checked in CI); the lower bound $\ge4N/7$ for all $N$ is also K (Neon, `SoSBarrier.sa2_full_four_sevenths_barrier`, which names the first round "$\mathrm{SA}_2^{\text{full}}$"). *Source:* Astra with Neon's moment witness. *Prior art:* Dash's 2001 thesis has the $N/2$ barrier for a different (Lovász–Schrijver) hierarchy; the exact value $4N/7$ was not found in the literature.

**Theorem 5.11 (first PSD separation).** The first PSD lift equals the first linear lift for $N\le14$ and is strictly smaller for every $N\ge15$; $25/3\le\mathrm{SA}_1^{+}(15)\le433/51$. For all $N\ge7$ and $L\ge1$, $(N+1)/2\le\mathrm{SA}_1^{+}(N)\le(N+L-1)(L+1)/(2L)$, so the limiting density is exactly $1/2$.

*Status:* C for the threshold (`lab/astra_psd_onset/`, `lab/astra_psd_cut/`), P for the window bound (`seats/astra-psd-windows.md`). *Source:* Astra. Burer–Vandenbussche [@burervandenbussche2006] report numerics only.

**Lemma 5.12 (subadditivity of $U$).** $U(a+b)\le U(a)+U(b)$, $U(1)\le1$, $U(3)\le2$, and $U(N)\ge r_3(N)$.

*Proof.* Given a feasible moment vector on $[a+b]$, restrict it to the moments supported in $\{1,\dots,a\}$, and translate those supported in $\{a+1,\dots,a+b\}$ to $\{1,\dots,b\}$. Every constraint of $U$ on a sub-interval (atoms, edge inequalities, their products with pair factors, and $y_T=0$ on 3-APs) is also a constraint on $[a+b]$, and translation maps 3-APs to 3-APs, so both restrictions are feasible; the objective splits. $U(1)\le1$ follows from the atom $1-x_1\ge0$ and $U(3)\le2$ from the edge $\{1,2,3\}$. The indicator of a 3-AP-free set gives a feasible integral point, so $U(N)\ge r_3(N)$. $\square$

*Formal scope (proof-checked).* The theorem `GrokU.lemma5_12` proves all four assertions. For the last one, `GrokU.r3_le_U` shifts a maximum 3-AP-free set from $\{1,\ldots,N\}$ to $\{0,\ldots,N-1\}$, constructs its feasible indicator moments and identifies their objective with the original cardinality. The rational dual bounds used in Theorem 5.13 are checked by the external certificate programs. [Lean proof and axiom queries](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/grok-dossier/lean-ci/proofs/GrokU.lean)

**Theorem 5.13 (second-round SA is strictly below one half from 17 on).** $U(N)<N/2$ for every $N\ge17$, and $U(N)\ge N/2$ for every $N\le16$. Moreover
$$\lim_{N\to\infty}\frac{U(N)}N=\inf_N\frac{U(N)}N\le\frac{U(26)}{26}\le\frac{123372457}{260000000}=0.47450945 .$$

*Proof.* For $N\le16$, $r_3(N)\ge N/2$ (A003002), so $U(N)\ge N/2$ by Lemma 5.12. Rational dual certificates give $U(N)<N/2$ for $N=17,\dots,26$: $N=17$–$19$ by Neon (AX07; Neon's $N=16$ certificate gives $U(16)\le8000009/10^6$, which is consistent with $U(16)\ge8$ and does not separate), $N=20$ by Astra ($U(20)\le1198211/125000$) and the Grok seat ($\le95855759/10^7$), and $N=17,20$–$26$ by the Grok seat, each re-verified by Neon's reconstructing verifier and by an independent Eshkol verifier. The Grok values are $U(17)\le2071583/250000$, $U(21)\le100402677/10^7$, $U(22)\le13100797/1250000$, $U(23)\le109452849/10^7$, $U(24)\le57044927/(5\cdot10^6)$, $U(25)\le118697327/10^7$, $U(26)\le123372457/10^7$ (1023 dual terms, 223 600 constraint rows; verified on 1 Dec 2026 by the Eshkol verifier and by Neon's reconstructing verifier with `--require-below-half`). (Before the $N=26$ certificate, $U(26)\le U(23)+U(3)\le12.9452849<13$ already closed $N=26$.) For $N\ge27$, Astra's block cover (`lab/atlas_review_20261130/SA_BLOCKS.md`, checked by `verify_sa_blocks.py` in CI) writes $N$ as a sum of certified blocks with strict per-block slack. The limit statement is Fekete's lemma applied to Lemma 5.12. $\square$

*Status:* C + P. *Source:* Neon (certificates 16–19, onset at 17), Astra (block subadditivity, $N\ge27$, $U(20)$), Grok seat (certificates 17, 20–26, closure of 22–26, limit bound). *Scope:* this is a statement about a relaxation. It says the relaxation's density bound falls below $1/2$; it says nothing new about $r_3$, whose density is far smaller. Edition 2.1 stated the limit bound from $N=25$ ($<0.47478931$); the direct $N=26$ certificate improves it (P-7). Astra's separate $N=26$ certificate (`lab/atlas_review_20261130/sa_N26.json`, $U(26)\le12.353687$) is consistent with it and weaker.

**Proposition 5.14 (order-two Lasserre).** $L_2(17)\le40007124496144471/(5\cdot10^{15})\approx8.00142<17/2$, $L_2(19)\le41311698349313621/(5\cdot10^{15})$ and $L_2(23)\le46363623121702599/(5\cdot10^{15})$; restriction to blocks gives limiting density strictly below $1/2$. Numerically (interior point, Clarabel through cvxpy), $L_2(n)=r_3(n)$ to six decimals for $9\le n\le17$.

*Status:* C for the three bounds (`lab/astra_lasserre2/check.py`, in CI), N for the equalities (`grok-dossier/lasserre2/run_n8_17.txt`). *Source:* Astra (certificates), Grok seat (numerical replay). *Open:* a rational certificate that $L_2(17)=8$; $L_2(n)$ for $n\ge18$ (11.4 GB at $n=18$ ran out of memory on the shared box).

## Constructions

**Proposition 5.15 (integer rounding in the leading Behrend objective).** For $N\ge2$ and $d>0$ let $g(d)=d\log2+2\log N/d$, the leading log-loss of Behrend's construction as a function of the dimension, minimised at $d^*=\sqrt{2\log N/\log2}$ with $g(d^*)=2\sqrt{2\log2\,\log N}$. For every real $\delta$ with $d^*+\delta>0$,
$$g(d^*+\delta)-g(d^*)=\frac{\log2\,\delta^2}{d^*+\delta}.$$
Hence rounding $d^*$ to the nearest integer ($|\delta|\le1/2$) costs at most $\log2/(4(d^*-\tfrac12))\sim(\log 2)^{3/2}/(4\sqrt{2\log N})\to0$ in the exponent, a multiplicative factor tending to 1 within this leading-term model. The coefficient $(\log 2)^{3/2}/(4\sqrt{2})$ is approximately $0.102014805$. Secondary terms of the construction and oscillations of the extremal function remain outside the scope of this estimate.

*Formal scope (proof-checked).* The module `BehrendRounding.lean` proves the real identity and half-step bound for a coefficient $a\ge0$ and a minimizer $t>1/2$. Its theorem `nearest_loss_small` gives a uniform threshold for the penalty to be smaller than any $\varepsilon>0$. The substitution $a=\log 2$, $t=d^*$ and the decimal approximation above are on paper.

*Proof.* Using $2\log N=d^{*2}\log2$: $g(d^*+\delta)-g(d^*)=\delta\log2-\frac{2\log N\,\delta}{d^*(d^*+\delta)}=\delta\log2\big(1-\frac{d^*}{d^*+\delta}\big)=\frac{\log2\,\delta^2}{d^*+\delta}$. $\square$

*Status:* P (exact identity), cross-checked numerically by the Grok seat (`seats/grok-google-ai-findings.tsv` GR97) and by Neon's Eshkol automatic differentiation ($0.1020148/\sqrt{\log N}$, C35). *Source:* Grok seat. It refutes a lead carried from an AI-generated transcript into several atlas files (E07).

**Proposition 5.16 (opposite regime, $N\le2k$).** For integers $k\ge3$ and $1\le N\le2k$: $r_k(N)=N$ if $N<k$; $r_k(N)=N-1$ if $k\le N\le2k-2$, or $N=2k-1$ with $k$ odd; $r_k(N)=N-2$ if $N=2k-1$ with $k$ even, or $N=2k$.

*Proof.* If $N<k$, the whole interval is progression-free. If $k\le N\le2k-2$, a $k$-AP with step $d\ge2$ needs $2(k-1)\le N-1$, impossible, so the $k$-APs are the runs $[s,s+k-1]$, $1\le s\le N-k+1$; all contain position $k$ (as $N-k+1\le k$), so deleting it suffices and one deletion is necessary. If $N=2k-1$ the $k$-APs are the $k$ runs, whose only common point is $k$, and the single step-2 progression $\{1,3,\dots,2k-1\}$, which contains $k$ iff $k$ is odd; for $k$ even, deleting $k$ and $1$ suffices. At $N=2k$ the two disjoint consecutive $k$-site blocks require at least two deletions. Removing $k,k+1$ hits every consecutive $k$-site interval and both step-two parity classes. A step of at least three requires a span of at least $3(k-1)>2k-1$. Thus two deletions suffice. $\square$

*Status:* P (all stated lengths) + K for every instance with $k\le5$ (`decide`, `grok-dossier/lean-core/GrokFinite.lean`) + C (the independent `lab/astra_boundary/check.py` replay checks the optimum and multiplicity for $3\le k\le50$ and $1\le N\le2k$). *Source:* OpenCode/canonical lane, corrected by Astra (CHANGELOG 0.3.0). The earlier statement "$r_k(N)=N-1$ for all $k\ge\lceil(N+1)/2\rceil$" (Grok ledger row OP01) is false at $N=2k-1$, $k$ even (first case $r_4(7)=5$); see E19.

## Saturation (the opposite problem)

**Theorem 5.17.** (a) Every inclusion-maximal 3-AP-free $A\subseteq[0,N)$ satisfies $2N\le2|A|+3|A|(|A|-1)$, and for every $N\ge1$ there is a maximal one with $|A|^2\le4N$; hence $\sqrt{2N/3}\lesssim s_3(N)\le2\sqrt N$, and $s_3(4^t)\le2^t$. (b) Every maximal 4-AP-free $A\subseteq[0,5^t)$ has $5^t\le|A|^2$, and there is one of size $3^t$.

*Status:* K (Neon, `Base4Saturation.opposite_erdos_142_theta_sqrt_all_N`, `opposite_erdos_142_pow4_exact`, `Base5Saturation4.opposite_erdos_142_k4_pow5_sandwich`; axioms within the standard three). *Source:* (a) is Csajbók–Nagy [@csajboknagy2025], Construction 4.12 and Theorem 4.13, here formalized from scratch by Neon; (b) is Neon's base-5 analogue; we found no source for it, but the search was short. Exact values: $s_3(n)$ for $n\le65$ and $s_4(n)$ for $n\le44$ (Neon, Rust); independently re-proved by MILP for $s_3$, $n\le49$, and $s_4$, $n\le39$, with all 109 witnesses re-checked in Eshkol (Grok, GR174).

**Finite saturation records (computer-assisted).** The Neon Rust enumeration gives $s_4(N)=13,14,14,15,15$ in order for $45\le N\le49$, followed by $s_4(N)=16$ for $50\le N\le54$. At lengths 45 and 46, CaDiCaL independently returned UNSAT for maximal sets of size at most 12 and 13, respectively. A separate SAT enumeration counts the minimum-size maximal sets as labelled subsets of $[N]$ for $25\le N\le35$. At $N=25$ the unique minimizer is $\{7,8,9,12,13,14,17,18,19\}$. At $N=33$ it is $\{6,10,12,14,15,17,19,20,22,24,28\}$. Positions start at one. Direct enumeration checks that each displayed set avoids four-term progressions and that adding any missing site creates one. At these two lengths, blocking the displayed minimizer at the certified minimum size leaves an unsatisfiable instance. Both drat-trim and CakeML accepted the uniqueness proofs. [Witnesses, counts and proof replays](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/saturation4_certificates/README.md)

## Formal statements

**Theorem 5.18 (library bridge).** The OpenAI `APFree` predicate and the Formal Conjectures [@firsching2026] `IsAPOfLengthFree` predicate agree for every $k\ge2$ and differ at $k=0$ and $k=1$. *Status:* K (Neon `FormalAudit.oai_eq_fc_of_ge_two`, zero axioms). *Source:* Neon. The mathematics is trivial; the formal cross-library check is, as far as we know, new.

**Proposition 5.19 (tautology).** The unconstrained statement "there exists $f:\mathbb N\to\mathbb N$ with $r_k(N)\sim f(N)$" is provable by $f:=r_k$. *Status:* K (Neon `FormalAudit.tautology_exploit_unconstrained_asymptotic`). The loophole was also flagged publicly by T. Bloom (X post of 28 Nov 2026, verified by the Grok seat).

**Proposition 5.20 (rounding and relative error).** Replacing $N$ by $2^{\lfloor\log_2 N\rfloor}$ can prevent relative error from tending to zero. Just below successive powers of two, the ratio of the rounded value to $N$ tends to $1/2$. Lean checks this obstruction in `PatchedGrammarRefutation`. The general conjecture in `lean/Erdos142Patched.lean` has one explicit `sorry`. Its specialization at $k=3$ invokes that same theorem. Both declarations depend on `sorryAx`.

## Groups and games

**Proposition 5.21 (Heisenberg versus abelian, order 64).** The maximum size of a subset of $H_4$ with no four distinct terms $a,ag,ag^2,ag^3$ is 32. For the same notion in abelian groups of order 64: $(\mathbb Z/4)^3$: 36; $(\mathbb Z/8)^2$: 28; $\mathbb Z_2^2\times\mathbb Z_{16}$: 32; $\mathbb Z_2\times\mathbb Z_4\times\mathbb Z_8$: 32; $\mathbb Z_{64}$: at least 24 (search hit its time limit). For odd moduli a change of coordinates maps right-power progressions in $H_m$ to affine progressions, so the hypergraph cannot distinguish the structures there; for $m=5$ the optimum lies in $[42,44]$.

*Status:* C ($H_4$: MCode via Tsotchke's libirrep, Astra's exhaustive certificate, Grok's independent replay; abelian controls: Grok, HiGHS optimality, single implementation except $(\mathbb Z/8)^2$, which Astra re-proved by integer exhaustion); K for the odd-modulus straightening (Astra, seven Lean declarations); the affine interval $[42,44]$ follows from Edel–Landjev's projective cap theorem and plane spectra. Astra also gives a direct 42-point witness and an elementary upper bound of 49 (`lab/astra_heisenberg/five.md`). *Reading:* "nilpotent is harder than abelian" is control-dependent at order 64: one abelian group is harder than $H_4$ and one is easier (E22, GR178).

**Proposition 5.22 (Maker–Breaker 3-AP game).** Maker, moving first, can force a 3-AP in $[N]$ iff $N\ge5$; moving second, iff $N\ge10$. For 4-APs with Breaker first, the threshold is 17. *Status:* C (Neon exact solver; Grok independent minimax for $N\le13$ and an independent negamax agreeing on 48 of 48 values, GR175). An online encyclopedia page claiming threshold 12 is contradicted. *Priority:* tiny exact game values of this kind are folklore-level; no source located.
