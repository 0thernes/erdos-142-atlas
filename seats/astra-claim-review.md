# Semantic audit of the parallel Erdős 142 dossiers

The strongest corrections concern three different mathematical objects. A finite interval can have higher density than the optimum on the infinite line. Multiplying an AP inequality by a variable *outside* that AP changes the Sherali–Adams relaxation. A bounded factor between two densities controls their logarithmic defects up to an additive constant but can obscure their ratio. Each issue has an explicit example below. The finite-state computations still supply useful theorems about bounded differences. The unrestricted asymptotic formula remains open. [Erdős Problems #142](https://www.erdosproblems.com/142)

## Snapshot and coverage

This review used the local worktree at commit `e403bc5cac0535059c1ea4227bd1a0e069726e7e`, including files that differed from the commit and untracked research. The table pins the bytes read, since the commit alone cannot reproduce that worktree. Each digest is SHA-256 of the concatenation, in case-sensitive increasing repository-relative POSIX-path order, of UTF-8 path, one zero byte, and the 32 raw bytes of the file's SHA-256. Directory traversal excludes `.git`, `.lake` and `__pycache__`.

| Scope | Files | Tracked at snapshot | Digest |
|---|---:|---:|---|
| `erdos142-codex-computation` | 6 | 6 | `e202e5592acebae9770462d68cc9187997008f22fb25f60e15c657d9761d7718` |
| `erdos142-opus-computation` | 309 | 188 | `dd8d2d0a7abdff832da49da342778baa814e79a123bbb523f4ab3f9530bf5d69` |
| `grok-dossier` | 45 | 37 | `0464c4ff60fada574dc7fefe772ceb84d9dd112125c52f255dba3bb34bb82f9c` |
| `mcode-lab` | 31 | 25 | `b484d6a4b5603ae5d2001dc1d70f78dd15ae6c9274eb77ca6d3ef00ac0c063f5` |
| `neon4-dossier` | 51 | 51 | `0cad20e95b69fbd81e1cea73913ca9a5e44442c28b9459e301ad00976b138e21` |
| `opus-dossier` | 60 | 35 | `eea7e2aa75d5ba4764531450a81d743423d3de8238004894be67aa74081ce022` |
| `research_notes` | 166 | 34 | `bb548aa3536685172bb27c2aef12bfc345f67df940624c768cb3394a88e40de9` |
| Root research, code, and companion artifacts | 44 | 44 | `3df792ff3374c81055de71c0e035f9d8acc61d60a73a03ce9a5e8f4355481917` |

Root selection used suffixes `.md .csv .tsv .py .json .txt .pdf .zip .cff .sha256 .png`, excluding names starting with `AUDIT_`, `MANIFEST` and `RELEASE_MANIFEST`. Across the 712 paths, 595 byte sequences were distinct. The scan decoded 679 text files, parsed all 117 JSON/JSONL files and read all 135 CSV/TSV files in this scope. Binary hashes document identity. Detailed mathematical scrutiny targeted hypothesis statements, claimed deductions, their implementations, tables, witnesses and disagreement reports. The scan provides no blanket certification of each line, embedded PDF theorem, solver, or external dependency. No author attribution or historical priority follows from a matching file hash.

The individually reviewed versions have the following SHA-256 hashes. MCode's paper was `409702b836ea4ab810f0d19289fcc26171461eda31db06a57aa2ba10ae254afe`, Neon's claims ledger `f87e9707fd3d811e4f207b3a73307d850c064f0676df699a140f315f106a0341`, Grok's paper `145ad7e1144963ab5c04f173f526489ca4039773c0416aac3429dfe35bb7ed4b`, and Opus's Round 3 `681bd6cad549a90409be9087443e3f59d359d05ba80f2d2191db1db05d7da233`. Atlas references below use the committed file, SHA-256 `e848eea6fd515fa92206894a7e3b103ec2ba3c2fa4dd4317323a80e10fac3ea9`.

## MCode's finite density, periodicity and numerical table

**MC1. The proposed definition and the finite inequality fail.** In the worktree paper, lines 78–84 take the maximum finite density over all positive interval lengths. This is 1 for every $k\ge3,D\ge1$ by taking a singleton interval. The intended density is $\beta_k(D)=\lim_{n\to\infty}R_{k,D}(n)/n$ where $R$ is the finite bounded-difference optimum. For $k=3,D=1$, every three consecutive positions contain at most two ones and the periodic word $110$ reaches $2/3$. On the two-point interval, $r_3(2)=2>2(2/3)$. This refutes lines 88, 332 and 333 as well. The valid bounds for $L=(k-1)D+1$ are $\beta_k(D)\le r_k(L)/L\le(1+D/L)\beta_k(D)$. The first follows by blocking an infinite admissible sequence into $L$-intervals. The second follows by separating copies of an optimal $L$-set with $D$ zeros. The existing Opus review already diagnosed the finite-bound problem and gives this repair at lines 802–804. [MCode paper](../mcode-lab/WHITE_PAPER_Erdos142.md) · [Opus review of MCode](../research_notes/Erdős%20142%20Opus%20research%20dossier/X_mcode_lab.md) · [Raff–Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/szemeredi.pdf)

**MC2. The periodic conclusion has a valid graph proof.** Line 101 assumes continuity of upper density in the product topology. Zeroing the central $2m+1$ sites of the periodic word $110$ gives admissible sequences of density $2/3$ converging pointwise to the empty configuration of density 0. It also assumes every subshift has a periodic point and shift invariance makes density constant on an orbit closure. A concrete counterexample to the latter is the sequence equal to $110110\ldots$ on the positive half-line and zero on the negative half-line. Its orbit closure contains the all-zero point. For the intended finite-type problem, represent a word as a walk through the legal $(k-1)D$-histories. Delete closed subwalks until a path with fewer vertices than the graph size remains. The closed subwalks have mean weight at most the maximum cycle mean. Thus every length-$n$ word has at most $n\beta+O_{k,D}(1)$ occupied positions. A maximizing cycle repeated periodically attains $\beta$. Lines 105 and 109–114 use the correct graph principle. [MCode paper](../mcode-lab/WHITE_PAPER_Erdos142.md)

**MC3. The table misprints a reproduced value.** At $(5,5)$ line 132 says $4/5$. The certificate gives $2/3$, with 590,631 legal histories, 1,106,528 edges, and repeating word `000111101111`. In this review, `python -B erdos142-codex-computation/finite_range.py verify` passed all 24 cases, including the integer inequality on every edge of this graph. The same row was already corrected by the Opus reviewer. The **NEW** entries for $(3,13)$ through $(3,16)$ and $(4,7),(4,8)$ at lines 134–143 also appear in Raff–Zeilberger's original table. Recomputing them supplies independent evidence. I separately checked every residue and step for the three distinct MCode words at lines 149–154. Their respective periods, populations and first bad positive differences are $(19,6,19),(11,6,11),(34,22,7)$. [Codex certificate table](../erdos142-codex-computation/README.md) · [Raff–Zeilberger, table on p. 2](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/szemeredi.pdf)

**MC3a. A short witness search does not compromise the Codex classification.** MCode line 452 calls the correct frontier “luck” because the preprocessing search ends at period 14. In the actual source, lines 54–60 discard cases only when a smaller family already certifies the bound or when a valid positive witness explicitly exceeds it. Every remaining family goes through an exact maximum-cycle-mean calculation at lines 61–69. The period-177 example demonstrates a real limitation of *standalone* bounded-period optimization. Its denominator already proves that no shorter period realizes $56/177$. It leaves the threshold classification with this fallback intact. [Classification source](../erdos142-codex-computation/constraint_cores.py) · [Opus cross-review](../research_notes/Erdős%20142%20Opus%20research%20dossier/X_mcode_lab.md)

## Closing the all-period gap in MCode's Roth comparison

**MC4. The all-period verdict has a short proof missing from the new section.** Lines 234, 250 and 254–258 assert a maximum over every $p\ge13$. Line 264 leaves the tail above 60 open apart from its separate period-177 calculation. The file `mcode_roth_escape.py` advertised at handoff lines 94–95 was absent from the scanned worktree. The conclusion for $D=12$ nevertheless follows without a tail estimate.

Write $c(p)$ for the largest subset of $\mathbb Z/p\mathbb Z$ avoiding $(a,a+d,a+2d)$ for **all nonzero residue differences**, allowing the first and third residues to coincide. For $p\ge14$ the integer periodic lift of any such set avoids steps $1,\ldots,13$. Consequently $c(p)/p\le\beta_3(13)=6/19$. For $p=13$, exhaustive enumeration of all 8,192 residue masks gives $c(13)=4$. The period-19 word above has six occupied positions and its first progression difference is 19. This proves

$$
\max_{p\ge13}c(p)/p=6/19<56/177=\beta_3(12),
\qquad 56/177-6/19=2/3363.
$$

More generally, for $D\ge1$ the supremum over $p>D$ is at most $\max\{c(D+1)/(D+1),\beta_3(D+1)\}$. This argument depends on the exact cyclic convention. The threshold in line 238 for exhausting all cyclic differences is $\lfloor p/2\rfloor$ when opposite differences are identified. At $p=6$, the largest set avoiding differences 1 and 2 has size 4, but the largest fully free set has size 2. At $p=14$ the corresponding values are 6 and 4. These are exact maxima, not just differing feasible sets. This standalone Python reproduces all three small checks.

```python
def cyclic_cap(p, largest_step):
    masks = {
        sum(1 << i for i in {(a + t*d) % p for t in range(3)})
        for a in range(p) for d in range(1, largest_step + 1)
    }
    return max(bin(w).count("1") for w in range(1 << p)
               if all((w & e) != e for e in masks))

assert cyclic_cap(13, 6) == 4
assert (cyclic_cap(6, 2), cyclic_cap(6, 3)) == (4, 2)
assert (cyclic_cap(14, 6), cyclic_cap(14, 7)) == (6, 4)
```

## Neon and the omitted Sherali–Adams inequalities

**NE1. Two table entries refute the equality in claim C19.** The ledger at line 41 and plotting code at line 141 claim that the optimum is identically $2N/3$ for $3\le N\le25$. At $N=4$ the 3-AP-free set $\{0,1,3\}$ has size 3. At $N=5$, $\{0,1,3,4\}$ has size 4. Their incidence vectors are feasible for any valid relaxation. Neon's JSON lines 1082 and 1092 give precisely 3 and 4. The alleged LP1 values are hard-coded at line 339 of the producer. The Opus review independently recorded these small counterexamples. [Neon claims](../neon4-dossier/CLAIMS.md) · [LP implementation](../neon4-dossier/lab/probe_wave2_flows.py) · [Stored optimization results](../neon4-dossier/lab/results/probe_wave2_flows.json) · [Opus review of Neon](../research_notes/Erdős%20142%20Opus%20research%20dossier/X_neon_4_dossier.md)

**NE2. At seven points the implemented LP and the full first lift have different exact optima.** Use the base inequalities $g_E=2-\sum_{i\in E}x_i\ge0$ for all 3-APs $E$. One round of Sherali–Adams multiplies each by $x_j$ and $1-x_j$ for **every** $j$ and multilinearizes, writing $x_i^2=x_i$ and $y_{ij}=x_ix_j$. Lines 311–327 implement these inequalities only for $j\in E$. The uniform values $x_i=2/3,y_{ij}=1/3$ satisfy the implemented system. For $j\notin E$, the omitted $(1-x_j)g_E$ takes value $2-2(2/3)-3(2/3-1/3)=-1/3$.

On $[0,7)$ the full lift has value exactly 4. The set $\{0,1,4,5\}$ is an integral witness. With $g_{abc}$ denoting $g_{\{a,b,c\}}$, the following sum of five valid lifted inequalities gives a matching rational dual certificate:

$$
(1-x_3)g_{012}+x_3g_{123}+x_3g_{345}+(1-x_3)g_{456}+x_3g_{036}
=4-\sum_{i=0}^6 x_i
$$

after multilinearization. The implemented LP has value exactly $14/3$ here. For the upper bound add twice $g_{012}$ and once each of $g_{345},g_{456},g_{135},g_{246},g_{036}$, then divide by three. Each site occurs with total weight one. The uniform assignment attains the bound. Thus an omitted pair of outside multipliers already changes the optimum. The separate Lean statement at lines 92–95 asserts feasibility of its scaled $(4,2,1)$ moments, positivity of a quadratic form, and objective $N/2$. Its half-density construction also satisfies the extra outside-multiplier inequalities. This finding concerns the claimed exact relaxation and evidence for it. [Formal statement](../neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean)

The same caution applies to C18 in the opposite direction. Its object is the **minimum** size of an inclusion-maximal set. The source includes an all-$N$ construction of size at most $2\sqrt N$ and a lower bound from saturation. Source inspection confirms those quantifiers. They concern a different extremal function from $r_3(N)$, the **maximum** size. I did not rebuild that Lean library in this audit. [Saturation theorem, lines 332–352](../neon4-dossier/lean/Neon4Erdos142/Base4Saturation.lean)

## Grok, Opus and the asymptotic inference

**GR1. The named conjectures are equivalent at their stated precision.** Grok's line 83 additionally says that *any* asymptotic transfers through the constant-factor sandwich and that $\delta(N)=r_k(N)/N$ is monotone. The latter fails at $k=3$, since $\delta(3)=2/3<3/4=\delta(4)$. For the former, a sandwich $b\le a\le Cb$ with $C>1$ permits $a=cb$ at any fixed $1<c<C$. Knowing $b\sim f$ cannot give $a\sim f$ from those inequalities alone.

The actual D1/O-C1 statements at hypothesis lines 44–60 prescribe $-\log\delta(N)\sim c(\log N)^\alpha$ and the analogous expression for $\beta$, with $c,\alpha>0$. Bounded multiplicative distortion costs $O(1)$ in the logarithm. For $L_D=(k-1)D+1$, passage from $L_D$ to intermediate $N$ costs at most $k-2$ in $r$, since $r$ is nondecreasing with increments at most one. As $r(L_D)\to\infty$, this changes $\delta$ by a relative $1+o(1)$. Also $\log L_D=\log D+O_k(1)$. These observations prove the named equivalence without a monotonicity error or the extra D2 hypothesis. A pointwise transfer of relative density is a stronger question. [Grok paper](../grok-dossier/WHITE_PAPER.md) · [Named hypotheses](../HYPOTHESES.md) · [Uniform logarithmic-average comparison](../SCALE_COMPARISON.md)

**OP1. The product bounds check out.** Round 3 lines 16–22 use digit spacing $2M-1$. Two successive low-digit differences lie in $[-M+1,M-1]$. Congruence modulo $2M-1$ then forces equality, and the high-digit differences agree as well. Together with subadditivity and $r_k(M)=M^{1-o(1)}$, this gives the stated uniform conclusion as the dilation tends to infinity. Holding the dilation fixed changes that limiting question. [Opus Round 3](../opus-dossier/DOSSIER_ROUND3.md)

**OP2. The hierarchy table does not exempt universal arithmetic sentences from independence.** Line 85 suggests such a distinction. A false universally quantified decidable predicate has a finite counterexample. A true one need not be provable by a given axiomatic system. Under the usual hypotheses for Gödel's second incompleteness theorem, consistency of ZFC has such a universal arithmetic presentation and cannot be proved in consistent ZFC. For full independence one also needs to exclude a false proof of inconsistency, for example assuming arithmetic soundness. The distinction is between a concrete counterexample and provability. The existing Opus-on-Opus review at lines 413 and 741 independently records this defect. Also, the existence of a real limit of a computable sequence has a Cauchy formulation $\forall m\,\exists N\,\forall n,n'\ge N$ with an appropriate computable precision predicate. The displayed existential-real syntax at line 81 does not establish a necessary fourth-level complexity. [Round 3](../opus-dossier/DOSSIER_ROUND3.md) · [Cross-review](../research_notes/Erdős%20142%20Opus%20research%20dossier/X_other_opus_dossier.md)

## A complete check on the digit-count dispute

**DG1. The normalized base-three digit count has a full interval of limit points.** The two subsequences reported at atlas lines 250 and 367 give genuine limits. Reading “two” as *exactly* two is incorrect. Opus's two-subsequence argument was already sufficient to exclude an asymptotic of the form $CN^\alpha$. The Grok scan checks four finite ranges. The following endpoint proof closes the gap between that evidence and the infinite claim.

For integer $m\ge0$ let $F(m)$ turn the binary digits of $m$ into ternary digits, with no digit 2. Set $q=\log_2 3$, $\alpha=1/q$. Then

$$
((m+1)^q-1)/2\le F(m)\le m^q.
$$

Induct using $F(2s)=3F(s)$ and $F(2s+1)=3F(s)+1$. The odd lower and even upper bounds follow by equality under the power rescaling $2^q=3$. The odd upper bound uses $(2s+1)^q-(2s)^q\ge1$. The even lower bound uses $3((s+1)^q-(s+1/2)^q)\ge2$, since the difference increases with $s$ and equals 2 after multiplication at $s=0$. For $A(N)=\#\{i<N:i\text{ has only ternary digits 0 and 1}\}=m$, strict increase of $F$ gives $F(m-1)<N\le F(m)$. Hence $N^\alpha\le A(N)\le(2N-1)^\alpha$. At $N=3^j$ the lower bound is exact. At $N=(3^j+1)/2$ one has $A(N)=2^j$ and the ratio tends to $2^\alpha$. One-step changes of the normalized count tend to zero, by the displayed bound and increments of at most one in $A$. Crossing every intermediate value infinitely often proves the cluster set $[1,2^\alpha]$. Formulae using $[1,N]$ differ at the endpoints by at most one count. Numerically $2^{1-\alpha}\approx1.2915$ and $2^\alpha\approx1.5486$. The latter is about 19.9% above the former. Neon's 16.60% uses the larger denominator. [Atlas](../ATLAS.md) · [Grok calculation](../grok-dossier/lab/g5_salem_spencer_limitset.py) · [Neon C14](../neon4-dossier/CLAIMS.md)

## Independent finite checks and residual gaps

**CE1. The archived Opus plateau potential passes an independent all-edge replay.** Note 27, lines 124–134, asks another reader to validate the precise compressed potential. I decompressed `out/run1/h_D19_p8_q27.u8.gz`, SHA-256 `cfd0f479ba8ddab2dfa16aa7522a67018ba31fe62ce365dc0f680ee92c8a9898`. The 14,273,328 raw bytes have SHA-256 `8819e2c0b2a8022d5ef6f3dd51eefb295817c5e2661921bd56b8a932a15172fa`. I used the separate C++ enumerator's increasing 38-bit state keys and both legal successors. For each edge with appended bit $b$, I evaluated $h(v)-h(u)-27b+8$. Of 19,925,242 edges, zero had negative slack, 15,392,494 were tight, the minimum slack was 0, $h(0)=0$, and $\max h=104$. In a negative control, changing byte zero to 255 produced exactly one failed edge and minimum slack $-255$. The temporary checker source had SHA-256 `2c9a3b8ee56bdcc81060a896b57c5716313c533592144f43b645a69205a7b394`. The certificate together with the period-27 witness proves $\beta_3(D)=8/27$ for $19\le D\le26$. [Certificate format and payload location](../erdos142-opus-computation/plateau_d19/README.md) · [Independent graph enumerator](../lab/neon_plateau_replay/audit.cpp) · [Opus note 27](../research_notes/Erdős%20142%20Opus%20research%20dossier/27_neon_plateau_certificate.md)

The pinned atlas contains mutually incompatible sentences at lines 120, 124 and 360. The interval upper bound $875/2774$ remains a valid older result. The later exact value supersedes line 124's “open.” Line 120 compares two drops. Their exact ratio is $(6/19-8/27)/(56/177-6/19)=295/9\approx32.78$. The text says ten times. Step 27 has a strict upper bound $517/1746$ from the critical-graph replay. A separate later run-count certificate reports the stronger interval $2/7\le\beta_3(27)\le384/1321$. Its replay is outside this dossier check. [Atlas](../ATLAS.md) · [Critical-graph replay](../lab/astra_step27/README.md) · [Later bound](../lab/astra_multilag/README.md)

**CE2. Positive witnesses and upper certificates have different replay coverage.** I checked range, size and all integer common differences for all 326 witnesses in Grok's four JSONL files. The ranges were exactly $N=1\ldots77,67,102,80$ for $k=3,4,5,6$ respectively. Fourteen corresponding upper thresholds are trivial because $r+1>N$. The remaining 312 rows record successful DRAT checks from their producer. Its lines 41–58 write CNF and DRUP files under a temporary directory. The scoped tree supplies hashes, rather than those 312 full original proof files. I did not replay all 312 UNSAT checks. For the independent Opus computation I likewise verified every nonempty witness in `results/exact_values.csv`, namely 33, 45 and 61 for $k=3,4,5$. Its summaries reach $N=152,109,107$ respectively, record one timeout per $k$, and report agreement with their OEIS inputs. These checks preserve the distinction between replayed witnesses, reported exhaustion, and external agreement. [Grok SAT producer](../grok-dossier/lab/g2_sat_cert.py) · [Opus verifier](../erdos142-opus-computation/src/verify_exact.py) · [Opus summary](../erdos142-opus-computation/results/exact_summary.json)

**Evidence that still requires separate work.** This review does not settle the true value at step 27, pointwise slow variation, or the unrestricted all-$N$ counting and asymptotic questions. Replicating a local graph computation, repairing a proof of cyclic optimization, and checking an interval example resolve specific statements. They give no estimate on the size of the set of unrestricted near-extremizers without another mathematical argument. The untracked research notes frequently predate later source revisions. In particular, claims about the original Cairn upload and the revised 555tery proof must identify their respective commit and Lean environment. The revised kernel replay is recorded separately. [Constant replay](astra-constant-replay.md) · [Main research report](../ERDOS_142.md)
