# Mirror Symmetry, Zero-Carry Rigidity, and Klein-Bottle Immunity (`lab/klein_bottle_immunity/`)

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean 4 proof](KleinBottleImmunity.lean) · [Axiom audit](axioms.txt) · [Python verifier](verify.py) · [Checksums](SHA256SUMS.txt)

*Not peer reviewed. The asymptotic formula sought in Erdős Problem #142 remains open.*

## Summary (Playbook #52 / Anomaly #33)

Forbids both ordinary $3$-APs ($a + c = 2b$, $a \neq c$) and reflected Klein-bottle triples $(2N + 2) - (a + c) = 2b$ ($a \neq c$) on $\{1, \dots, N\}$:

1. **Universal Mirror-Symmetry Criterion (`reflSym_ap3Free_implies_kleinFree`):** Every reflection-symmetric $3$-AP-free subset of $\{1,\dots,N\}$ is automatically strongly Klein-bottle-free.
2. **Universal Mirror-Gap $\frac{2}{3}$ Lower Bound (`mirrorList_nodup`, `mirrorList_sound`):** For every $N, L \ge 1$ with $3L \le N + 1$, mirroring any $3$-AP-free $E \subseteq \{1,\dots,L\}$ yields a disjoint, reflection-symmetric, strongly Klein-bottle-free set of size $2|E|$, giving $3 r_3^{\mathrm{KB}}(3L) \ge 2 r_3(3L)$ for all $L \ge 1$.
3. **Universal All-$m$ Szekeres Crystal Immunity (`szekeres_zero_carry_klein`, `szekeres_crystal_klein_immune`):** Every Szekeres crystal $S_m \subseteq \{1,\dots,T_m\}$ ($T_m = (3^m+1)/2$, $|S_m| = 2^m$) is reflection-symmetric and strongly Klein-bottle-free for all $m \ge 1$.
4. **Universal Behrend-Scale Odd-Base Zero-Carry Immunity (`behrend_odd_base_zero_carry`, `behrend_const_sum_klein_free`, `behrend_odd_dD_all_slices_klein_free`):** For every odd base $B = 2D + 1 \ge 3$ and dimension $d \ge 1$, zero carries occur in $X + Z + 2Y + 1 = B^d$, forcing $2\Sigma = dD$ on any constant-digit-sum slice; every slice with $2\Sigma \neq dD$ (and every constant-sum slice automatically when $d D$ is odd) is strongly Klein-bottle-free with zero Behrend exponent loss.
5. **Pure-Kernel First Split & Healing Witnesses (`kb_20_upper_8`, `witness20_*`, `witness25_*`, `witness30_*`, `witness41_*`):** Pure-kernel bitmask branch-and-bound certifies $r_3^{\mathrm{KB}}(20) = 8 < 9 = r_3(20)$, paired with exact healing witnesses at $N = 25, 30, 41$.

## Reproduction

```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true KleinBottleImmunity.lean
python3 -B verify.py
tectonic paper.tex
```
