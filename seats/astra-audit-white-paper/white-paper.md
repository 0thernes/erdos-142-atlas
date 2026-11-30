# What bounded differences reveal about Erdős #142

**An audit of extremal density, stability and the first failed relaxation**  
0thernes research workspace · Codex/Astra research synthesis · 30 November 2026

For fixed $k\ge3$, let $r_k(N)$ be the largest number of elements one can select from $\{1,\dots,N\}$ while avoiding every nonconstant $k$-term arithmetic progression. Erdős asks for an independently specified $f_k$ with $r_k(N)/f_k(N)\to1$. This remains open for triples. A related experiment forbids only selected common differences. There a finite computation can establish an exact density, classify every maximizing invariant measure, and prove where a proposed method stops improving. The distinction matters because even an exact answer to each small experiment leaves an uncontrolled passage to growing differences. [Erdős, 1980, pp. 91–93](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=4) · [Erdős, 1981, section II.1](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=4)

**Three conclusions.** When triples with steps 1 through 19 are forbidden, the maximum density is $8/27$. It stays there through step 26. All 81 maximizing periodic orbits have period 27. Even an aperiodic word approaching the maximum must contain step-27 triples at asymptotic density $8/27$ on the intervals where it maximizes. Adding step 27 actually changes the extremal problem. With every step through 27 forbidden, the certified interval is

$$\frac27\ \le\ \beta_3([27])\ \le\ \frac{384}{1321},\qquad
\frac{384}{1321}-\frac27=\frac{46}{9247}.$$

A larger problem keeping only average counts of runs has the exactly known, strictly higher optimum $25/86$. Three short periodic words attain it in mixture. Counting runs conditionally on nearby occupied sites gives the stated improvement of $1/113606$. This identifies information that the scalar counts discard. [Neon plateau and its replay](../../lab/neon_plateau_replay/README.md) · [Equality graph](../../lab/astra_step27/README.md) · [Relaxation and counterexample](../../lab/astra_multilag/README.md)

| Question | Evidence and conclusion |
|---|---|
| How densely can one avoid fixed steps? | A word gives a lower bound. An integer inequality checked on every transition gives an upper bound for arbitrary interval lengths. |
| Must every optimizer repeat? | The 81 ergodic maximizing laws are periodic. An individual maximizing word can remain at positive density distance from every one of them. |
| Does a fixed-step certificate determine $r_3(N)$? | A bounded number of prescribed steps leaves a positive avoiding density. Szemerédi's theorem gives $r_3(N)/N\to0$ when all differences in each interval are forbidden. |

The cited computational results belong to the corresponding contributors. The local findings below have certificate, ordinary-proof or source-review status as indicated. This is an AI-generated working paper in the owner's shared research repository. External peer review and an unrestricted asymptotic remain open.

<!-- page -->

## 1. From a finite word to an upper bound for all words

For finite $S\subset\mathbb N_{>0}$ let $f_{k,S}(N)$ be the largest admissible size in $[N]$, and set $\beta_k(S)=\lim_{N\to\infty} f_{k,S}(N)/N$. Splitting the interval gives subadditivity and hence the limit. A state of $(k-1)\max S$ bits remembers enough history to decide if an appended one completes a forbidden progression. A directed edge appends a bit, with weight equal to that bit. Cycle removal bounds the asymptotic weight of an arbitrary walk by the largest mean weight of a cycle. Repeating a maximizing cycle attains equality. This finite-range approach precedes the atlas. [Raff and Zeilberger](https://arxiv.org/abs/0907.2831) · [MCode's finite-range paper](../../mcode-lab/WHITE_PAPER_Erdos142.md)

For triples with forbidden steps $S=[19]$, 38-bit histories give $14{,}273{,}328$ states and $19{,}925{,}242$ edges. On every edge $u\to v$ appending $b$, an integer potential satisfies $h(u)-h(v)\ge27b-8$, with $0\le h\le104$. A length-$N$ walk with $O$ ones therefore has $27O\le8N+104$. A period-27 word with eight ones gives the lower bound and survives through step 26. Monotonicity in the set of forbidden steps proves the plateau.

Equality edges have $h(u)-h(v)=27b-8$. A maximizing closed walk uses only such edges. The replay finds precisely 81 recurrent components containing cycles, all simple 27-cycles. One can also see the count arithmetically. Select two child residues out of three modulo 3, two lifts of each modulo 9, and two further lifts of each modulo 27. This yields $3^{1+2+4}=2187$ distinct eight-point sets. For a nonzero modular step, the first nonzero digit takes the three progression terms to three different children of a common prefix, and one child is unavailable. Every set has 27 distinct translates because its size 8 is coprime to 27. Their 81 rotation classes match the full recurrent list. The digit argument constructs the examples. The upper certificate and component enumeration prove exhaustiveness. [Graph proof and ternary classification](../../lab/astra_step27/README.md) · [Complete orbit list](../../lab/astra_step27/result.json)

For a shift-invariant distribution, the expectation of $h(u)-h(v)$ is zero. If the mean occupation is $8/27$, then the nonnegative edge slack has expectation zero. A stationary flow on the resulting equality graph assigns zero weight to edges outside its cycles, since a finite stationary flow decomposes into cycles. Each of the 81 simple cycles has one uniform invariant law. Every maximizing law is a mixture of those 81 laws, and the ergodic maximizers are exactly the individual laws. Empirical measures on intervals approaching $8/27$ have only such mixtures as limit points. Maximization along a subsequence of long intervals imposes this conclusion along that subsequence. [Proof for arbitrary infinite words](../astra-periodic-stability.md)

The classification also has a finite error estimate. The verified potential has integer slack. If $q$ edges on an interval have positive slack, then $q\le8N-27O+104$. A run of tight edges spends at most 126 edges before reaching the surviving incoming core. Contracting that core into strongly connected components gives 1,390 vertices in an acyclic graph, so the run crosses components at most 1,389 times. Consequently at most $1516q+1515$ edges on the interval can lie outside the maximizing cycles. For any fixed window length, the fraction of windows failing to follow a single maximizing orbit tends to zero along optimizing intervals. The maximizing orbit can vary from window to window. [Core counts and finite stability inequality](../astra-periodic-stability.md)

<!-- page -->

## 2. Aperiodic extremizers and progressions they must contain

The ordinary ternary set $P=\{0,1,3,4,9,10,12,13\}$ and Neon's witness $Q=\{5,7,8,10,14,19,25,26\}$ occupy distinct rotation classes. Both are digit-tree constructions. The second evades affine equivalence to the *particular* ordinary ternary set. Choosing retained children separately in different branches gives a larger family. These observations reconcile the two descriptions of the witness. [Neon's witness](../../lab/neon_plateau_replay/README.md) · [Full classification](../../lab/astra_step27/result.json)

![Occupied residues of two period-27 optimizers. Only residue 10 is occupied in both rows.](phase-patterns.png)

At stage $j$, concatenate $27j$ positions of $P$, 54 zeros, $27j$ positions of $Q$, then 54 zeros. The gaps exceed the maximum span 38 of a forbidden triple. Guards occupy a vanishing proportion of the prefix, and each pattern occupies half the remaining positions. The density tends to $8/27$. For any fixed repeating 27-periodic comparison pattern $R$, the limiting disagreement fraction is

$$\frac{|P\mathbin\triangle R|+|Q\mathbin\triangle R|}{54}
\ \ge\ \frac{|P\mathbin\triangle Q|}{54}=\frac7{27}.$$

Equality holds for $P$ or $Q$. Changes at lag 27 can occur only near boundaries, whose neighborhoods have zero upper Banach density. Thus the frequency of a local defect can vanish while global distance from every single periodic maximizer stays positive.

For a quantitative statement, zero-extend a finite admissible interval of length $N$. Write $O$ for its ones and $M_d$ for the number of occupied $n$ with vacant $n-d$. A verified potential gives $M_{27}\le8N-27O+112$. Along the 27 residue classes, a run of $\ell$ ones contributes $\max(0,\ell-2)$ step-27 triples. If $s$ counts singleton runs, the number of wholly internal triples is exactly $O-2M_{27}+s$, hence at least $55O-16N-224+s$. When $O/N\to8/27$, their frequency tends to $8/27$ as well. Pairs at lags 9 and 18 instead have universal limiting frequency $4/27$, one overlap in each of four occupied residue classes modulo 9. [Marker certificate](../../lab/astra_phase_breaks/README.md) · [All-step estimate and aperiodic proof](../astra-periodic-stability.md)

There is a finite test at every step. Let $A$ be the occupied set inside the interval, zero outside, and put $C_d=|A\cap(A+d)\cap(A-d)|$. Write $d=27q+r$ with $|r|\le13$. Translation by 27 changes membership in each direction at $M_{27}$ sites. Telescoping the two translated factors through $|q|$ shifts gives $|C_d-C_r|\le2|q|M_{27}$. Here $C_r=0$ for $r\ne0$ and $C_0=O$. Thus the limiting triple frequency on optimizing intervals is zero for each fixed $27\nmid d$ and $8/27$ for each fixed $27\mid d$. The same estimate controls a growing step range whenever its maximum times $8N-27O+112$ is $o(N)$.

<!-- page -->

## 3. The first drop and a limit of the method

The eight points of $P$ also work modulo **28** through step 27. Their representatives are in $[0,13]$, so a midpoint congruence modulo 28 gives ordinary equality. Reducing an equality modulo three and successively removing its lowest digit forces all three points to coincide. Hence $2/7$ is a lower bound. The earlier period-28 entry at cutoff 19 already implies this lower bound, since steps 1 through 19 cover all nonzero classes modulo 28 up to sign. The direct verifier tests 756 starting-residue and step combinations. Bounded searches through period 55 support the lower endpoint among those periods. Timeouts at larger sampled periods leave open a denser word. [Construction and bounded-search evidence](../../lab/astra_step27_lower/README.md)

In a word avoiding triples of step $d$, every run of ones in a residue class modulo $d$ has length at most two. For a finite interval extended by zeros this gives $2M_d\ge O$. The all-edge potentials below hold on every cutoff-19 word. Constants come from their verified height ranges.

| Further forbidden steps | Certified inequality on a finite interval | Limiting upper bound |
|---|---|---|
| $27$ | $27O-8N+M_{27}\le112$ | $16/55$ |
| $21,27$ | $168O-50N+7M_{27}+M_{21}\le786$ | $25/86$ |

Substituting $M_d\ge O/2$ in the second row gives $172O\le50N+786$. Forbidding all steps through 27 includes these two. This strengthens the earlier upper certificate $517/1746$. [All-edge replay and coefficient sharpness](../../lab/astra_phase_breaks/README.md)

**Why scalar run counts stop here.** Keep every cutoff-19 constraint and impose only the stationary inequalities $2M_d-O\ge0$ at further lags. Combine complete cycles of periods 27, 21 and 28 with multiplicities $3,3,1$. Their lengths total 172 and their occupied counts total 50. Their respective counts $(O,M_{21},M_{27})$ are $(8,6,0),(6,0,6),(8,7,7)$. The combined average therefore saturates both lag inequalities, and the other 25 hold as well. This proves the exact optimum of the relaxation with all 27 scalar inequalities. A mixture here is a convex combination of stationary orbit laws with weights proportional to contributed length.

A genuine word also satisfies $b_{i-1}b_i(1-b_{i-27}-b_{i+27})\ge0$ pointwise when step 27 is forbidden. The mixture has total $-6$ for this statistic across the 172 representative sites. It violates genuine feasibility. This test separates that mixture. Replacing the period-27 component by another critical orbit gives aggregate zero for this test at the same density. Enforcing it alone therefore leaves the relaxed optimum unchanged. [Three-orbit certificate, exact weights and local separation](../../lab/astra_multilag/README.md)

**A strict improvement using two local tests.** For a stationary word put $\alpha=\mathbb E[b_i]$, $m_d=\mathbb E[b_i(1-b_{i-d})]$ and $\ell_d=\mathbb E[b_{i-1}b_i(1-b_{i-d}-b_{i+d})]$. If step $d$ is forbidden, then $m_d\ge\alpha/2$ and $\ell_d\ge0$. A new all-edge potential on the same cutoff-19 graph proves

$$3873\alpha+19m_{21}+161m_{27}+12\ell_{21}+6\ell_{27}\le1152.$$

The forward interaction in $\ell_d$ can be shifted back by $d$ inside its stationary expectation, so every score fits the available history. Substitution yields $3963\alpha\le1152$, or $\beta_3([19]\cup\{21,27\})\le384/1321$. Thus the scalar optimum exceeds even this upper bound by $1/113606$. The two additional steps suffice. The exact extremal density and optimality among stronger local statistics remain open. [Localized certificate](../../lab/astra_multilag/local_test.cpp) · [All marker data and replay](../../lab/astra_multilag/README.md)

<!-- page -->

## 4. Changing the quantifiers changes the answer

**An adversary chooses $s$ steps.** Let $\gamma_k(s)=\inf_{|S|=s}\beta_k(S)$, with positive integer steps of arbitrary size. The sparse-difference note proves the following comparison uniformly in $k\ge3$ and $s\ge1$.

$$\frac{r_k(s)}{4s-2}\ \le\ \gamma_k(s)\ \le\ \beta_k([s])\ \le\ \frac{r_k(s)}s.$$

The upper bound partitions the integer word into blocks of length $s$. For the lower bound take an optimal $k$-free subset of $\{0,\ldots,s-1\}$. Put each selected index into a separate half-cell of width $1/(4s-2)$ on a circle partitioned into $2s-1$ equal cells. If the image of a progression lies in these half-cells, the errors of consecutive second differences have absolute value below one. Integrality forces them to vanish, so the cell indices form an ordinary progression and hence coincide. The circle step must then be within $1/[2(2s-1)(k-1)]$ of an integer. By the union bound one can choose a rotation speed avoiding this small neighborhood for all $s$ prescribed differences. A uniform starting phase now selects $Nr_k(s)/(4s-2)$ sites in expectation for each finite $N$. This comparison transfers a diverging leading logarithmic deficit to within bounded additive error. A persistent error of even one in the deficit still multiplies the predicted cardinality by $e^{-1}$. [Full sparse-difference proof](../astra-sparse-differences.md)

For triples and exactly two prescribed steps the proposed complete classification is an ordinary mathematical derivation. Divide the pair by its common divisor. If neither primitive step is divisible by 3, the maximum density is $2/3$. Otherwise call the multiple of three $v$ and the other step $u$. The deficit below $2/3$ is $2/[3(u+2v)]$ when $u\equiv1\bmod3$, and $1/[3(u+v)]$ when $u\equiv2\bmod3$. The worst pair is therefore a dilation of $\{1,3\}$, with density $4/7$. It is possible to check this case directly. Five sites in seven leave only three possible pairs of vacancies that meet all consecutive triples, and each permits the step-three triple $1,4,7$. The cyclic residues $0,2,3,5$ modulo seven attain four sites. Priority for the full classification remains unresolved. [Derivation, witnesses and prior-art boundaries](../astra-pair-formulas.md)

**Letting the progression length grow.** With $\alpha_k(N)=r_k(N)/N$, Szemerédi gives $\lim_{k\to\infty}\lim_{N\to\infty}\alpha_k(N)=0$. In the reverse order $k>N$ makes the constraint empty, so the iterated limit is 1. The discrepancy persists with $k$ much smaller than $N$. Take a prime $p\le k$ and $m=\lceil\log_pN\rceil$. Removing one base-$p$ digit at each position of $\mathbb Z/p^m\mathbb Z$ leaves density $(1-1/p)^m$ and avoids $p$-term progressions with a step nonzero modulo $p^m$. The lowest nonzero digit of the step visits all $p$ possible children. Averaging translates gives the same density lower bound on the interval. This prime-digit argument recovers a regime already covered by Brown and Freedman (1989), Theorem 1 and Corollary 1. Choosing a prime between $k/2$ and $k$ proves $\alpha_{k(N)}(N)\to1$ if $k\log k/\log N\to\infty$. Brown and Freedman also observed that there are slowly growing schedules with density tending to zero. The local diagonal note combines the two regimes along one nondecreasing $k(N)=o(\log N)$ so that every value in $[0,1]$ is a subsequential limit. Its construction alternates jumps to a dense regime and long intervals with $k$ frozen. At fixed $k$, a single endpoint moves the density by at most $1/(N+1)$, forcing passages near each intermediate value. Priority for this last formulation is undetermined. [Szemerédi](https://doi.org/10.4064/aa-27-1-199-245) · [Brown and Freedman, 1989](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) · [Joint limits and growing progression length](../astra-diagonal-limits.md)

<!-- page -->

## 5. What the unrestricted interval problem still requires

Write $G_3(N)=\log(N/r_3(N))$ with natural logarithms. Raghavan's version 3, Theorem 1.4, states $G_3(N)\ge c(\log N/\log\log N)^{1/6}$. Kelley–Meka already exclude $r_3(N)\sim CN/(\log N)^A$ for every fixed $A$ and $C>0$. On the construction side, Elsholtz, Hunter, Proske and Sauermann obtained a leading coefficient $2\sqrt{\log(24/7)}$. At a pinned subsequent revision, 555tery's Lean theorem gives, for every $C>2\sqrt{\log(250/73)}$, a lower bound $r_3(N)\ge N\exp(-C\sqrt{\log N})$ at all sufficiently large $N$. The two coefficients are approximately 2.22003935 and 2.21901012, respectively. A smaller coefficient improves a construction. Their comparison uses $250\cdot7<24\cdot73$. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1.Thmtheorem4) · [Kelley–Meka](https://arxiv.org/abs/2302.05537) · [EHPS](https://arxiv.org/abs/2406.12290) · [555tery's theorem](https://github.com/555tery/quandle-orbit-series/blob/b5741cbf519bfdd39a075be5c543ffe9eed05ffa/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean#L1754)

**Status matters to the numerical window.** Raghavan is a preprint. A criticism of the printed auxiliary Theorem 4.9 appears in the Kıral manuscript and Grok's audit. The displayed window uses Theorem 1.4 as stated. The disputed auxiliary statement calls for a separate proof audit. Kıral's further claimed improvement also awaits independent adjudication. The local stock-Lean replay concerns **555tery's pinned construction**, with credit to 555tery and the disclosed assistance on that work. With the stated upper theorem the bounds give

$$\frac16\ \le\ \liminf_{N\to\infty}\frac{\log G_3(N)}{\log\log N}
\ \le\ \limsup_{N\to\infty}\frac{\log G_3(N)}{\log\log N}\ \le\ \frac12.$$

Neither exponent endpoint is identified as a limit. The classical 1980 question about $r_j/r_{j+1}$ has a different quantifier. Combining Raghavan's bound with O'Bryant's construction gives $r_3/r_{65}\to0$. Factoring this quotient into 62 adjacent ones proves that **some** fixed $3\le j\le64$ has adjacent-ratio liminf zero along a subsequence. It does not identify a $j$ having a full limit of zero. [Kıral](https://doi.org/10.5281/zenodo.24643030) · [Grok's criticism ledger](../../grok-dossier/WHITE_PAPER.md) · [Construction replay and attribution](../astra-constant-replay.md) · [O'Bryant](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

**What a formal answer would say.** If the proposed formula is $N\exp(-E_k(N))$, its ratio to $r_k(N)$ tends to one exactly when $E_k(N)-G_k(N)\to0$. A bounded nonzero constant is enough to break equivalence. Opus exhibited the reflexive witness obtained by filling an unrestricted answer slot with $r_k$ itself. The later local audit gives a concrete rational-arithmetic/log/exp grammar with no sequence oracle and a positive $\{1,2\}$-valued diagonal sequence inequivalent to every expression in any prescribed countable list. The diagonal sequence establishes that the specification can exclude some sequences. Membership for the specific $r_k$ remains open. Nine Lean declarations were checked locally with standard axioms. The chosen grammar is an example, and Erdős prescribed no such grammar. [Upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/b33be91e8e889f85f7de0506442871927212ab35/FormalConjectures/ErdosProblems/142.lean) · [Opus witness](../../opus-dossier/lean/Opus142Vacuity.lean) · [Lean specification audit](../astra-formula-audit.md)

For fixed $k\ge4$, the OpenAI manuscript's Theorem 1.1 claims a density bound of the form $C_k\exp[-c_k(\log N)^{\varepsilon_k}]$. Its Lean model specifies a weaker quantitative bound $C_k\exp[-c_k(\log\log N)^{1+\eta_k}]$, and the named comparator target is a reciprocal-sum consequence. An evidence label for any one of these statements cannot be transferred to the other two. [Manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) · [Lean model](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L38) · [Comparator target](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/159.md)

<!-- page -->

## 6. Evidence, attribution and open tests

**Prior papers reviewed.** The earlier 12-page root research packet combines frontier history, a comparison of interval scales, the optimal-half experiment and finite certificates. The GLM/OpenCode atlas supplies the bounded-difference research program and its claims register. The Opus rounds and the separately reconciled Opus research dossier examine source versions, formula fidelity, finite counts, competing judgments and the distinction between repeated reviews and independent checks. Neon supplies the original $8/27$ plateau computation, witness and a second verifier. The MCode white paper, which credits Alexander Stephen Donahue and MiniMax Code, develops the finite-density framework and checks the 256 subsets of $[8]$. The Grok white paper and its seven-page PDF describe a hostile audit with SAT certificates, game and counting experiments, and criticisms of specific source statements. Their statements are dated snapshots. The later pinned 555tery replay and the step-27 certificates supersede older uncertainty on those specific checks. [Root packet](../../Erdos-142-research.pdf) · [GLM atlas](../../ATLAS.md) · [Opus rounds](../../opus-dossier/DOSSIER_ROUND3.md) · [Reconciled Opus report](<../../reports/Erdős 142 Opus research dossier.md>) · [Neon dossier](../../neon4-dossier/NEON4_MASTER_DOSSIER.md) · [MCode paper](../../mcode-lab/WHITE_PAPER_Erdos142.md) · [Grok paper](../../grok-dossier/WHITE_PAPER.pdf)

**Research contributions.** Alex Donahue (0thernes) owns the workspace and requested the research. Codex/Astra produced this synthesis, the local cutoff-19 replays and mathematical deductions credited to its linked notes. These use Neon's graph baseline and published work of the named mathematicians. The article reports its own scope of verification. No external review of this paper is recorded. Project role labels for collaborative seats do not establish who first proved an external theorem.

**Reproduction.** From the repository root, the commands below exercise independent failure modes. These runs reconstruct the equality graph and orbit list, check the scalar and localized potentials against all 19,925,242 transitions, re-evaluate the finite rational obstruction and test all modular triples of the lower witness.

~~~text
python -B lab/astra_step27/replay.py --check
python -B lab/astra_phase_breaks/replay.py
python -B lab/astra_multilag/replay.py
python -B lab/astra_multilag/replay_local.py
python -B lab/astra_step27_lower/search.py --verify-only
~~~

**Four unresolved tests.** A verified period with density strictly larger than $2/7$ would improve the lower endpoint. An inequality cutting below $384/1321$ would improve the upper endpoint. The surviving candidates are constrained by correlations at both lags, and a certificate must control every admissible flow. A quantitative classification of how the critical graphs change as $D$ grows would address the gap between fixed and growing differences. Finally, even a successful leading-scale law for $G_k$ would require additive error tending to zero to yield the ratio-one formula. The current paper establishes none of these four endpoints.

**Reporting references.** The supplied `White Papers` folder contains the merged *Defensible Independent AI Research Playbook* v1.3. Its statement-fidelity discussion and sections 2–4 distinguish verification, provenance and AI assistance. The supplied `Repo Checklist` contains *Build Standard* v1.2.0 and its generated template. B01, B05, B22 and B41 address reproducibility, falsifiability, formal specification and limitations. These documents informed reporting. Their publication workflows are outside this mathematical study. The papers and certificate files linked above supply the mathematical evidence.
