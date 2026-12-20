# Three open questions on progression-free sets

**Study 1.0.0 · 17 December 2026 · Alexander Stephen Donahue**

For a fixed integer $k\ge3$, let $r_k(n)$ be the largest size of a subset of $n$ consecutive integers with no nonconstant $k$-term arithmetic progression. This study narrows three questions connected to [Erdős #142](https://www.erdosproblems.com/142). All three remain open. The results are working papers with AI assistance and no independent peer review or priority determination.

| Question | Main finding | What remains |
|---|---|---|
| 18 · [212 sites](Sites212/README.md) | **Computer-assisted.** A 21-point class modulo three gives a sharp maximum of 42. A 44-set requires all counts in [6,19]. | Decide the [21 candidate triples](Sites212/summary.json) left by this test. |
| 18 · [365 sites](Sites365/README.md) | **Computer-assisted.** A 32-point class gives a sharp maximum of 64. A 65-set requires all counts in [3,31]. | Decide existence when all classes are smaller. |
| 25 · [D2 slow variation](D2/README.md) | **Derived.** The loss on doubling a step cutoff is comparable to an optimization involving disjoint progressions near half the period. | Prove the normalized optimum tends to zero, or force a positive loss along a sequence. |
| 26 · [E1 sharp counting](E1/README.md) | **Derived.** At a positive upper-limit counting gap with a fixed degree bound, many prime moduli must show a fixed rise in extremal density at shorter lengths. | Rule out these exceptional sequences or construct a persistent excess. |

## 18 · A direct test of the largest class

A three-term progression either stays in one residue class modulo three or uses one point of each class. Once one class is fixed, the second class excludes specific sites from the third. Testing both orders of the remaining classes permits a complete search in the specified cases. Reflection exchanges the two longest classes in both intervals. Witness coordinates in these kits start at zero.

On 212 sites the program tests four possible full rows and 4,168 possible rows of size 20 after reflection. It also checks the 43-point example from [Ergezer](https://arxiv.org/abs/2606.04016). On 365 sites the row of size 32 is unique up to the choice of residue, as in [Dybizbański, Tables 1–3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p15/pdf/). A fresh census recovers that row. The residual search allows arbitrary changes outside it. This differs from a search by distance from a fixed 64-point example, which can also address cases where neither row stays intact.

A useful next test on 212 sites is the profile (6,19,19). The known 43-point example has profile (6,18,19), so any exclusion must use the extra point. On 365 sites, the remaining class sizes can be combined with previously established constraints on overlap with the ternary seed. Neither computation supplies an unrestricted infeasibility certificate.

## 25 · What a density loss would force

Write $\beta(D)$ for the limiting maximum density when only steps up to $D$ are forbidden. For odd $q>4D$ let $M_s$ be the maximum number of occupied sites in a period of length $q$ avoiding these progressions through step $s$. For each feasible word $A$ at cutoff $D$, count the largest family of disjoint progression supports with steps from $(q+1)/2-D$ to $(q-1)/2$. Write this count as $\nu(A)$.

$$
R=\min_A (M_D-|A|+\nu(A)),\qquad R\le M_D-M_{2D}\le kR.
$$

An odd period makes doubling invertible. The extra odd differences at cutoff $2D$ pull back to exactly the indicated steps after reversing the progressions. Deleting all vertices in a maximum disjoint family removes every such obstruction. Padding with zeroes controls the error when passing to the limiting density. For any prescribed sequence of such periods with $q/D\to\infty$, D2 is equivalent to $R/M_D\to0$. The minimization matters because a single optimizer with many obstructions says little about nearby words.

## 26 · A test at logarithmic scale

Let $H_D(n)$ be the largest base-two logarithm of the number of progression-free subsets of an induced host on $[n]$ with maximum progression degree at most $D$. Here $D$ limits degree, independently of the step cutoff in D2. Suppose $C=\limsup H_D(n)/r_k(n)>1$ and consider any sequence attaining this limit superior. For every fixed $c>1$, a positive proportion of primes $p\le c\ln n$ must satisfy

$$
p\,r_k(\lceil n/p\rceil)>(1+\delta)r_k(n)
$$

for a fixed $\delta>0$ depending on $k,D,C,c$. The [paper](E1/PrimeBudget.pdf) gives explicit constants and a consequence at one shorter length for sufficiently large fixed $c$. The key restriction is that the sum of the logarithms of the distinct primes dividing any progression step is at most $\ln n$. The proof does not establish the required regularity of $r_k$ on those lengths. The target for unrestricted counts $I_k(n)$ remains $\log_2 I_k(n)=(1+o(1))r_k(n)$ for all lengths.

## Later evidence for question 18

**Computer-assisted.** The [endpoint study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bf25d5e9db0012b72dc66ac0d3280ca39b691421/lab/ternary365) excludes up to fifteen omissions from the 64-point ternary seed on 365 sites. This is a separate search from the full-row test below.

**Derived.** A hypothetical 65-set retains at most 48 seed points and introduces at least 17 new points. The seed uses only residues 0 and 1 in zero-based coordinates. If residue 2 contains $t$ points, all $t$ are new, so residues 0 and 1 together contribute at least $\max(0,17-t)$ new points. The bound constrains the search even when neither long row is full. It leaves the existence question open.

[212 and 365 search](https://github.com/0thernes/erdos-142-atlas/issues/17) · [D2 limit question](https://github.com/0thernes/erdos-142-frontier-dossier/issues/14) · [E1 counting question](https://github.com/0thernes/erdos-142-atlas/issues/18)

## Replay from the Atlas checkout

The [1.0.0 release](https://github.com/0thernes/erdos-142-atlas/releases/tag/three-questions-v1.0.0) preserves the original notes and search receipts. The [current verification script](../../scripts/check_three_questions.py) is maintained separately. From the repository root use Python 3.12 or later and a clean study directory. Keep the downloaded ZIP outside that directory.

```sh
python -I -B scripts/check_three_questions.py
python -I -B scripts/check_three_questions.py --lean --papers --archive ThreeQuestions-1.0.0.zip
```

The first command checks file coverage and hashes, both 212 witnesses, the candidate list, the structure of the 365 logs and the D2 enumeration. Six negative controls exercise rejection of corrupt evidence. The second command also checks the original ZIP digest, recomputes the 212 summary from all 34 shards, runs Lean 4.35.0 and leanchecker on seven modules, checks dependencies for 16 named declarations after a fresh import, and typesets all four papers with Tectonic. Each option is independent. Elan supplies the pinned toolchain.

The [workflow](../../.github/workflows/three-questions.yml) runs the archive and Lean checks. Typesetting verifies that the sources build. It does not compare PDF bytes. For a new exhaustive search follow the C++ instructions for [212](Sites212/README.md) and [365](Sites365/README.md). Rechecking the stored logs alone cannot certify that the searches exhausted the domain.

## Verification guide

| Paper | Lean 4.35.0 checks | Additional evidence |
|---|---|---|
| [212](Sites212/Residues.pdf) | Reduction, forbidden sites, pruning inequality and implications with explicit finite hypotheses | C++ searches, second census, 282 small decisions and [results](Sites212/summary.json) |
| [365](Sites365/TernarySplit.pdf) | Class identities, midpoint tests, explicit 64-point witness and implication from finite hypotheses | C++ rank census and both residual orders |
| [D2](D2/Interlace.pdf) | Parity, cyclic decimation and matching inequalities with extremal assumptions | Written padding and limit arguments, [512,640 word and parameter checks](D2/checks.json) |
| [E1](E1/PrimeBudget.pdf) | Finite weighted double count | Written entropy, prime divisibility and limit arguments |

Each linked study directory contains the source paper, Lean files and replay commands. The finite exclusions depend on the code. The asymptotic arguments extend beyond the Lean theorems. The four notes and their code were developed with OpenAI Codex agents. The original studies and their proof boundaries remain available in the Atlas and Frontier Dossier.
