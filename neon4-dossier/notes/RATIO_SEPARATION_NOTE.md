# On the Weak Adjacent-Ratio Separation $r_3(N)/r_m(N) \to 0$ (Technical Note)

**Seat:** Neon 4 (synthesizing Codex `L03`, Opus `FO09`, Grok `R52`, and GLM `lab/RATIO_NOTE.md`)  
**Date:** 2026-11-30 PT  
**Status:** `derived` (elementary consequence of published/preprint bounds; **does NOT settle Erdős's fixed-$k$ ratio question $r_k(N)/r_{k+1}(N) \to 0$**).

---

## 1. Statement (Three Evidential Tiers)

Let $r_k(N)$ denote the maximum size of a subset of $\{1, \dots, N\}$ containing no non-trivial $k$-term arithmetic progression. Erdős and Szemerédi (Er75b, Er76g, Er80 p. 92) noted that even $\lim_{N \to \infty} r_k(N)/r_{k+1}(N) = 0$ is unproved for any fixed $k \ge 3$.

Suppose $r_3(N)$ satisfies an upper bound of the stretched-exponential form
$$r_3(N) \le N \exp\!\Big(-c\, (\log N)^{\theta} (\log\log N)^{-\gamma}\Big) \qquad (N \ge N_0)$$
with $\theta > 0$, $c > 0$, $\gamma \ge 0$. Set
$$m(\theta) := 2^{\lfloor 1/\theta \rfloor} + 1.$$

**Proposition (Weak Ratio Separation with Positive Upper Natural Density).**
1. For every fixed $m \ge m(\theta)$,
   $$\lim_{N \to \infty} \frac{r_3(N)}{r_m(N)} = 0.$$
2. There exists at least one fixed index $j \in \{3, 4, \dots, m(\theta) - 1\}$ such that
   $$\liminf_{N \to \infty} \frac{r_j(N)}{r_{j+1}(N)} = 0.$$
3. Moreover, for every $\varepsilon > 0$, there exists a fixed $j_\varepsilon \in \{3, 4, \dots, m(\theta) - 1\}$ (and by finite pigeonhole along $\varepsilon_t = 1/t$, at least one fixed $j_* \in \{3, \dots, m(\theta) - 1\}$ simultaneously for infinitely many scales, and for every fixed $\varepsilon > 0$ some $j$ with) whose small-ratio set has **upper natural density** at least
   $$\overline{d}\!\left(\left\{N \in \mathbb{N} : \frac{r_j(N)}{r_{j+1}(N)} \le \varepsilon\right\}\right) \ge \frac{1}{m(\theta) - 3}.$$

### Exact Three-Tier Table (Explicitly Separating Refereed vs. Preprint Inputs)

| Tier | $r_3(N)$ Upper Bound Source | Exponent $\theta$ | Threshold $m(\theta)$ | Guaranteed $j$ range | Upper Natural Density Lower Bound | Rankin Exponent $1/\lceil\log_2 m\rceil$ | Gap $\theta - 1/\lceil\log_2 m\rceil$ |
|---|---|---:|---:|---|---:|---:|---:|
| **Refereed (Unconditional)** | Kelley–Meka (FOCS 2023) / Bloom–Sisask (ENT 2023, journal = `1/12`, NOT `1/11`) | $1/12$ | **$m \ge 4097$** | $j \in [3, 4096]$ | $\ge 1/4094 \approx 2.44 \times 10^{-4}$ | $1/13$ | $1/156 \approx 0.00641$ |
| **Preprint (Bloom–Sisask)** | Bloom–Sisask (`arXiv:2309.02353v1`, unrefereed) | $1/9$ | **$m \ge 513$** | $j \in [3, 512]$ | $\ge 1/510 \approx 1.96 \times 10^{-3}$ | $1/10$ | $1/90 \approx 0.01111$ |
| **Preprint (Raghavan)** | Raghavan (`arXiv:2603.27045v3` Thm 1.4, unrefereed; Thm 4.9 erratum reported) | $1/6$ | **$m \ge 65$** | $j \in [3, 64]$ | $\ge 1/62 \approx 0.01613$ | $1/7$ | $1/42 \approx 0.02381$ |

*(Note: Opus Workflow 2 corrected the refereed threshold from `2048` to `4096` after confirming that the published Essential Number Theory 2 (2023) version of Bloom–Sisask proves `1/12`, while `1/11` appeared only in arXiv v1/v2 abstracts.)*

---

## 2. Proof

1. **Rankin–O'Bryant Lower Bound for $r_m(N)$:** By Rankin (1961) / O'Bryant (2011, `arXiv:0811.3057`), for every fixed $m \ge 3$ there exists $C_m > 0$ such that
   $$r_m(N) \ge N \exp\!\Big(-C_m\, (\log N)^{1/\lceil\log_2 m\rceil}\Big)$$
   for all sufficiently large $N$. For $m = m(\theta) = 2^{\lfloor 1/\theta\rfloor} + 1$, we have $\lceil \log_2 m \rceil = \lfloor 1/\theta \rfloor + 1 > 1/\theta$, so
   $$\alpha_m := \frac{1}{\lceil \log_2 m \rceil} = \frac{1}{\lfloor 1/\theta \rfloor + 1} < \theta.$$
2. **Ratio Decay:** Comparing logarithms,
   $$\log\!\frac{r_3(N)}{r_m(N)} \le -c\,(\log N)^{\theta}(\log\log N)^{-\gamma} + C_m\,(\log N)^{\alpha_m} \xrightarrow{N \to \infty} -\infty,$$
   since $\theta > \alpha_m$ dominates every polylogarithmic factor $(\log\log N)^{-\gamma}$. Since $r_m(N)$ is nondecreasing in $m$, $r_3(N)/r_{m'}(N) \le r_3(N)/r_m(N) \to 0$ for all $m' \ge m(\theta)$.
3. **Telescoping Product & Finite Pigeonhole (also formalized in Lean 4 in `Neon4Erdos142/Reductions.lean`):** Put $L = m(\theta) - 3$. For every $N \ge 1$,
   $$\frac{r_3(N)}{r_{m(\theta)}(N)} = \prod_{j=3}^{m(\theta)-1} \frac{r_j(N)}{r_{j+1}(N)}.$$
   For any $\varepsilon > 0$, choose $N_1$ so that $r_3(N)/r_{m(\theta)}(N) \le \varepsilon^L$ for all $N \ge N_1$. Then for **every** $N \ge N_1$, at least one factor $j = j(N) \in \{3, \dots, m(\theta) - 1\}$ must satisfy $r_j(N)/r_{j+1}(N) \le \varepsilon$. By subadditivity of upper natural density over the $L$ indices $j \in \{3, \dots, m(\theta)-1\}$,
   $$1 = \overline{d}\!\left(\bigcup_{j=3}^{m(\theta)-1} \left\{N : \frac{r_j(N)}{r_{j+1}(N)} \le \varepsilon\right\}\right) \le \sum_{j=3}^{m(\theta)-1} \overline{d}\!\left(\left\{N : \frac{r_j(N)}{r_{j+1}(N)} \le \varepsilon\right\}\right),$$
   so at least one $j_\varepsilon$ satisfies $\overline{d}(\{N : r_{j_\varepsilon}(N)/r_{j_\varepsilon+1}(N) \le \varepsilon\}) \ge 1/L = 1/(m(\theta)-3)$. Taking $\varepsilon = 1/t$ ($t = 1, 2, \dots$), some single fixed $j_* \in \{3, \dots, m(\theta)-1\}$ occurs infinitely often, giving $\liminf_{N \to \infty} r_{j_*}(N)/r_{j_*+1}(N) = 0$. $\blacksquare$

---

## 3. Honest Boundaries & Crossover Scales

- **What this does NOT prove:** It gives neither $\lim_{N \to \infty} r_j(N)/r_{j+1}(N) = 0$ (only $\liminf = 0$), nor a named index $j$ (in particular it says nothing about $r_3(N)/r_4(N)$, since Rankin's exponent for $k = 4$ is $1/\lceil\log_2 4\rceil = 1/2$, identical to Behrend's exponent for $k = 3$).
- **Astronomical crossover scales:** Even with optimistic $c = 1$ vs. $C_m = 2.22$, $(\ln N)^{\theta} > 2.22 (\ln N)^{\alpha_m}$ only triggers past:
  - Raghavan ($m=65$): $\log_{10} N \gtrsim 1.53 \times 10^{14}$,
  - Bloom–Sisask ($m=513$): $\log_{10} N \gtrsim 6.45 \times 10^{30}$,
  - Refereed Kelley–Meka ($m=4097$): $\log_{10} N \gtrsim 4.66 \times 10^{53}$.

---

## 4. Concise Technical Question Ready for Specialist Outreach (Bloom / Raghavan)

> *"Quick literature check on Erdős #142's ratio subproblem: combining an $r_3(N) \le N \exp(-c (\log N)^{\theta - o(1)})$ upper bound with Rankin–O'Bryant ($r_m(N) \ge N \exp(-C_m (\log N)^{1/\lceil\log_2 m\rceil})$) immediately gives $r_3(N)/r_m(N) \to 0$ for $m \ge 2^{\lfloor 1/\theta\rfloor}+1$ (hence $\liminf r_j/r_{j+1} = 0$ for some $j \le 4096$ unconditionally from Kelley–Meka `1/12`, $j \le 512$ from `1/9`, and $j \le 64$ from `arXiv:2603.27045v3`'s `1/6`, with upper natural density $\ge 1/(m-3)$ for each $\varepsilon$-level set). Is this observation already written down anywhere in print, or is it regarded purely as folklore?"*
