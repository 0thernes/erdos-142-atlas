# Frequently asked questions about Erdős #142

**What does Erdős #142 ask?** For fixed $k\ge3$, let $r_k(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ containing no $k$-term arithmetic progression with positive common difference. The question asks for an explicit function $g_k$ such that $r_k(N)/g_k(N)\to1$ as $N\to\infty$. It remains open even for $k=3$. [Problem statement](https://www.erdosproblems.com/142)

**Why do sources give different prize amounts?** The problem registry records offers of 10,000 USD in 1981 and 1,000 USD in 1997. It separately attributes the question about the order of magnitude to the 1980 survey and a 1999 collection. That question asks for bounds within constant factors. [Problem history and sources](https://www.erdosproblems.com/history/142)

**What does $\beta_k(D)$ measure?** Restrict the positive common difference to $1,\ldots,D$. Then $\beta_k(D)$ is the limiting maximum proportion of an interval that can be occupied while avoiding these progressions. For fixed $k$ and $D$, the limit is rational and a periodic construction attains it. [Cutoff tables and sources](../papers/suite/FRONTIER-ADDENDUM.md)

**How does the cutoff density compare with $r_k(N)$?** For integers $k\ge3$ and $D\ge1$, set $L=(k-1)D+1$ and $\delta_k(n)=r_k(n)/n$. The following bounds hold.
$$
\beta_k(D)\le\delta_k(L)\le\left(1+\frac{D}{L}\right)\beta_k(D).
$$
On an interval of length $L$, every $k$-term progression has common difference at most $D$. For the other inequality, repeat an optimal $L$-site word, placing $D$ empty sites between copies. [Scale comparison](../SCALE_COMPARISON.md)

**Why is cutoff 12 unusual for triples?** A period-177 witness attaining $\beta_3(12)=56/177$ contains a triple of difference 13. For comparison, among periods $p\ge13$ the largest density of a cyclic set avoiding triples of all nonzero residue differences is $6/19$. The exact difference is $2/3363$. [Cyclic convention, proof and limitations](../papers/suite/FRONTIER-ADDENDUM.md)

**Where can I check a theorem or manuscript?** The claim register and formalization guide identify mathematical statements, proof files, computed cases, and literature reports. Each Lean theorem carries its hypotheses, and the axiom audit records which of the patched conjecture declarations still depend on an admission. [Claim register](../CLAIMS.md) · [Formalization guide](../FORMALIZATION.md)

**How do I add a finding?** Follow the claim schema and seat rules, then record the source, proof or executable check. [Agent instructions](../AGENTS.md) · [Merge protocol](../seats/MERGE_PROTOCOL.md)

**How do I reproduce the checks?** Start with the repository quickstart. The checklist gives the scanner commands and explains how the publication checks differ from mathematical proof. [Quickstart](../README.md#quickstart) · [Repository checklist](../repo-checklist/README.md)
