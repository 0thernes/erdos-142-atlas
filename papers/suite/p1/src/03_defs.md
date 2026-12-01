# Definitions and notation

<!-- include: common/notation.md -->

**Finite interval laws.** For $k\ge 1$, embedding an admissible set in a longer interval gives $r_k(N)\le r_k(N+t)$ for $t\ge 0$. Removing the last $t$ sites gives $r_k(N+t)\le r_k(N)+t$. In particular the maximum increases by at most one when a single site is added. If $N<k$, a progression of positive common difference cannot fit, and $r_k(N)=N$. Every progression of length $\ell\ge k$ begins with one of length $k$, so $r_k(N)\le r_\ell(N)$. These five statements are proved in Lean (ASTINTERVAL). For example, $r_3(2)=r_3(3)=2$ and $r_3(4)=3$. The set $\{1,2,4\}$ gives the last lower bound, and the full four-site interval contains $1,2,3$. [Formal statements and proofs](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lean/IntervalLaws.lean)

**Progressions.** A $k$-AP is a set $\{a,a+d,\dots,a+(k-1)d\}$ with $d\ge1$. $r_k(N)$ is as in §1; $r_k(N)\le r_{k+1}(N)$ because a $k$-AP-free set is $(k+1)$-AP-free. $\alpha_k(N)=r_k(N)/N$.

**Bounded differences.** For $D\ge1$ let $f_{k,D}(n)$ be the maximum number of ones in a 0/1 word of length $n$ with no $k$ ones in positions $a,a+d,\dots,a+(k-1)d$ for $1\le d\le D$. Write $f_D=f_{3,D}$. The bounded-difference density is $\beta_k(D)=\lim_{n\to\infty}f_{k,D}(n)/n$ (Lemma 5.1). This model is due to Raff and Zeilberger [@raffzeilberger2009]; the atlas calls the sequence $D\mapsto\beta_k(D)$ the *D-flow*.

**Counting.** $I_3(N)$ is the number of 3-AP-free subsets of $[N]$ (A051013). $T(N,j)$ is the number of $j$-element 3-AP-free subsets (A334187), and $Z_N(z)=\sum_j T(N,j)z^j$ is the *independence polynomial* of the 3-AP hypergraph $H_3(N)$. "Top-coefficient log-concavity at $N$" means $T(N,r-1)^2\ge T(N,r-2)T(N,r)$ with $r=r_3(N)$.

**Saturation.** $s_k(N)$ is the minimum size of an inclusion-maximal $k$-AP-free subset of $[N]$ (the "opposite" of #142).

**Cyclic.** $\operatorname{cap}_3(\mathbb Z_n)$ is the maximum size of a subset of $\mathbb Z/n\mathbb Z$ with no nontrivial 3-AP (A304884).

**Relaxations.** Let $H_3(N)$ be the 3-uniform hypergraph on $[N]$ whose edges are the 3-APs. All relaxations below maximise $\sum_i y_{\{i\}}$.

* *First-round Sherali–Adams* $\mathrm{SA}_1(N)$: moments $y_S$ for $|S|\le2$ satisfying the products of each edge inequality $x_a+x_b+x_c\le2$ and each bound $0\le x_i\le1$ with one further factor $x_j$ or $1-x_j$ [@sheraliadams1990].
* *First PSD lift* $\mathrm{SA}_1^{+}(N)$: $\mathrm{SA}_1$ plus positive semidefiniteness of the $(N+1)\times(N+1)$ moment matrix [@burervandenbussche2006].
* *Pure linear second-round Sherali–Adams* $U(N)=\mathrm{SA}_{R2}(N)$: degree-3 moments, constraints are (a) all eight sign patterns $\prod_{i\in T}x_i^{\pm}\ge0$ on triples $T$ ("atoms"), (b) each edge inequality $2-x_a-x_b-x_c\ge0$, and (c) each edge inequality multiplied by $x_ux_v$, $x_u(1-x_v)$, $(1-x_u)x_v$ or $(1-x_u)(1-x_v)$; with $y_T=0$ for every 3-AP $T$. No PSD constraint. This is exactly the formulation reconstructed by `neon4-dossier/lab/verify_sa_round2_certs.py`.
* *Order-two Lasserre* $L_2(n)$: moments $y_S$ for $|S|\le4$, $y_\varnothing=1$, $y_S=0$ if $S$ contains a 3-AP, and $(y_{I\cup J})_{|I|,|J|\le2}\succeq0$ [@lasserre2001]. (The atlas also calls this "Boolean SoS4".)

**Groups.** In the Heisenberg group $H_m$ with elements $(x,y,z)\in(\mathbb Z/m)^3$ and product $(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$, a right 4-progression is $\{a,ag,ag^2,ag^3\}$ with four distinct elements.

**Games.** In the Maker–Breaker 3-AP game on $[N]$ two players alternately claim unclaimed integers; Maker wins by owning a 3-AP.

# Verification architecture

The atlas uses four layers of evidence, each with a different failure mode.

1. **Lean 4 kernel.** Zero-Mathlib projects (`neon4-dossier/lean`, Lean 4.35.0; `lean/`, the patched #142 statement) are built in CI with `lake build --wfail`, `leanchecker`, an axiom audit (`#print axioms` within `propext`, `Classical.choice`, `Quot.sound`) and a negative tamper test that must fail. Neon additionally reports five independent kernels (leanchecker, leanchecker-paranoid, con-leche, con-ron, nanoda) accepting all 40 audited declarations (Neon C32; single run on the MSI, not re-run in CI). Mathlib drafts (`erdos142-opus-computation/lean_drafts`, `neon4-dossier/upstream-proposal`) compile in an optional workflow (`.github/workflows/grok-lean-mathlib.yml`) and carry 8 quarantined `sorry`s (§11).
2. **Exact certificates.** Bounded-difference upper bounds are integer potential certificates: for a target density $p/q$, every legal transition in a finite history graph satisfies an integer inequality whose closure proves $q\,f_D(n)\le pn+M$ (Lemma 5.2). Lower bounds are explicit periodic words checked at every cyclic start. Relaxation upper bounds are rational dual certificates whose constraint rows are *reconstructed from symbolic tags* by the verifier, never read from the certificate.
3. **SAT.** 312 nontrivial CNF proofs behind the Grok seat's finite $r_k$ upper bounds were regenerated and their hashes matched; each passed `drat-trim` (Astra replay, `lab/astra_audit/verify_grok_encoding.py`). Since v0.5.0 all 312 also pass the playbook's verified chain `drat-trim -L` → LRAT → `cake_lpr` (CakeML, proved correct in HOL4; GR206). For every $k\ge 2$ and every finite interval, Lean proves that the progression clauses hold exactly on the subsets containing no $k$-term progression of positive common difference (`Erdos142Sat.satisfies_rows_iff_apFree`). Lean also proves that the G2 sequential counter admits an assignment to its auxiliary variables exactly when at least the target number of sites are selected. This covers every threshold from one through the interval length, including both endpoint encodings. The combined theorem is `G2SequentialCounter.g2_model_iff`. A finite replay numbers the auxiliary variables in first-use order and matches all 312 archived CNF digests. A general proof of the numbering and DIMACS serialization remains open. The $r_3(212)$ search uses a different order-encoded prefix counter. Lean characterizes its logical encoding in `SatPrefixCounter.exists_extension_iff`; this result alone gives neither value for $r_3(212)$.
4. **Independent replay.** Wherever possible a result is reproduced by a second seat with different code (for example Neon's Rust $\beta_3(19)$ solver against Astra's C++ replay; Neon's SA$_{R2}$ certificates against an Eshkol verifier written by the Grok seat). Results with only one implementation are flagged.

The CI workflow `.github/workflows/ci.yml` regenerates the registers and runs 50 unit tests on Linux, Windows and macOS, and about 45 certificate checkers and the Lean kernel audit on Linux; and is *informational*: a red run is recorded as a finding, not used as a gate. A separate blocking workflow (`grok-novelty-gate.yml`) refuses any register row labelled "new" without a prior-art citation.
