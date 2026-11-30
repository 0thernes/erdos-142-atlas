# 03 · k = 3 LOWER bounds and constructions for r_3(N) (Erdős #142 dossier)

> AI-assisted working notes by `claude-opus-5-5` (research subagent 03), compiled 2026-11-29. Not peer-reviewed; nothing here was checked by a human specialist. Scope: constructions / lower bounds for r_3(N) and close variants (Z_N, [N]^d, F_p^n, consequences for k ≥ 4, Behrend graphs briefly). Upper bounds → file 02; k ≥ 4 and r_k/r_{k+1} → file 04; exact values and AI search → file 05; analogues → file 06; beliefs and heuristics → file 08b.

**Tags.** [PROVEN] = complete proof in a published paper or an arXiv preprint (preprints are marked "preprint"); [CONSENSUS] = standard textbook or folklore fact, not re-derived from the original this session; [HEURISTIC] = my inference, well supported; [SPECULATION] = guess; [UNVERIFIED] = reported by a source I could not confirm. "Own computation" = Python scripts run this session (method and code sketch in Q5).

**Normalization warning (read this first).** Constants are quoted in two incompatible conventions, and secondary sources (including AI search summaries) mix them up.

- Base-2 form: r_3(N) ≥ N·2^{−(C+o(1))·√(log₂ N)}.
- Natural-log form: r_3(N) ≥ N·exp(−(c+o(1))·√(ln N)), with c = C·√(ln 2) ≈ 0.83255·C.
- Recipe for every Behrend-type construction (own derivation, consistent with Green–Wolf, EHPS and Hunter's Prop. 1.2): if the construction keeps a fraction e ("efficiency") of each coordinate, then C = 2·√(2·log₂(1/e)).

| Construction | efficiency e | C (base 2) | c (natural log) | ratio to Behrend |
|---|---|---|---|---|
| Behrend 1946 (and Elkin, Green–Wolf, O'Bryant) | 1/2 | 2√2 ≈ 2.82843 | 2√(2 ln 2) ≈ 2.35482 | 1 |
| Hunter, arXiv 2401.16106 v1 (Jan 2024) | √(9/32) ≈ 0.53033 | 2√(log₂(32/9)) ≈ 2.70561 | 2√(ln(32/9)) ≈ 2.25256 | 0.95658 |
| **EHPS, arXiv 2406.12290 (Jun 2024), current record** | √(7/24) ≈ 0.54006 | **2√(log₂(24/7)) ≈ 2.66654** | **2√(ln(24/7)) ≈ 2.22004** | 0.94276 |

(All decimals: own arithmetic.)

---

## Q1. Classical lower bounds, 1936–2011: exact forms and constants (Erdős–Turán/greedy, Salem–Spencer, Behrend, Moser, Elkin, Green–Wolf, O'Bryant)

### Takeaway
From 1946 until 2024 the leading term never moved: r_3(N) ≥ N·2^{−(2√2+o(1))√(log₂ N)}, i.e. c = 2√(2 ln 2) ≈ 2.355. All improvements in that period changed only the polylogarithmic factor. Behrend's refined bound has a factor (log N)^{−1/4}. Elkin (2008/2011) turned it into (log N)^{+1/4}, a gain of Θ(√log N). Green–Wolf (2008/2010) gave a short torus proof of Elkin's bound. O'Bryant (2011) made the constant explicit: ≈1.2535·(2 log₂ N)^{1/4}. Salem–Spencer (1942) and Moser (1953) are weaker: N^{1−(ln 2+ε)/ln ln N} for Salem–Spencer, and n^{1−c/√log n} with a non-optimized c for Moser. Moser's set, however, is a single explicit infinite sequence.

### Cited Findings
- **Erdős–Turán 1936 / base-3:** they gave a construction of size Θ(n^{log₃ 2}) (≈ n^{0.631}). This is the set of integers whose base-3 digits are all 0 or 1 [PROVEN] — [Elkin, arXiv 0801.4310, abstract/intro](https://arxiv.org/abs/0801.4310).
  - Moser records Szekeres's conjecture v((3^k+1)/2) = 2^k, which would give v(n) ≤ c·n^{log 2/log 3}. He reports that Salem and Spencer disproved it [PROVEN] — [Moser 1953, Canad. J. Math. 5](https://doi.org/10.4153/CJM-1953-027-0).
  - Green (2026) says the Szekeres conjectures reported by Erdős–Turán turned out to be badly wrong, and that the Salem–Spencer and Behrend constructions were the only progress for 15–20 years [CONSENSUS] — [Green, J. London Math. Soc. (2) 113 (2026) e70483](https://doi.org/10.1112/jlms.70483).
- **Salem–Spencer 1942**, Proc. Nat. Acad. Sci. USA 28 (1942) 561–563 — bibliographic data from the [EHPS bibliography](https://arxiv.org/pdf/2406.12290). Moser quotes their bound as eq. (1.1): for every ε > 0 and n large, v(n) > n^{1−(log 2+ε)/log log n} [PROVEN] — [Moser 1953](https://doi.org/10.4153/CJM-1953-027-0).
  - The OCR of Moser's scanned page is garbled at this point; I read it as above.
  - The form is consistent with the "KD method" bound n^{1−(1+ε)/lg lg n} (base-2 logs) in [Gasarch–Glenn–Kruskal 2025, arXiv 2501.01634](https://arxiv.org/abs/2501.01634).
- **Salem–Spencer construction** [CONSENSUS; not re-read from the 1942 original this session]: integers whose base-d digits are all below d/2, so that no carries occur, and in which every digit value occurs equally often.
- **Salem–Spencer is weaker in Z:** Hunter says Salem–Spencer-type properties are more flexible than Behrend's, but perform much worse quantitatively in the integer setting [PROVEN, as a remark] — [Hunter, arXiv 2401.16106v1 §1.2](https://arxiv.org/pdf/2401.16106v1).
- **Salem–Spencer in F_p^n:** an adaptation gives ((p+1)/2)^{n−o(n)} [PROVEN] — [EHPS intro, citing Alon–Shpilka–Umans Thm 2.13](https://arxiv.org/pdf/2406.12290).
- **Behrend 1946**, Proc. Nat. Acad. Sci. USA 32 (1946) 331–332 [EHPS bibliography](https://arxiv.org/pdf/2406.12290). The bound as quoted by Moser, eq. (1.2): v(n) > n^{1−(2√(2 log 2)+ε)/√(log n)} for n large [PROVEN] — [Moser 1953](https://doi.org/10.4153/CJM-1953-027-0). This equals N·exp(−(2√(2 ln 2)+ε)√ln N) = N·2^{−(2√2+o(1))√(log₂ N)}.
- **Behrend's refined form** with the log factor: r_3(N) ≫ N·2^{−2√2√(log₂ N)}·(log₂ N)^{−1/4}.
  - EHPS say Behrend's original o(1) term "encapsulated" this (log₂ N)^{−1/4} factor [PROVEN] — [EHPS §1](https://arxiv.org/abs/2406.12290).
  - Elkin and Green–Wolf state Behrend's bound in this form — [Elkin abstract](https://arxiv.org/abs/0801.4310); [Green–Wolf, arXiv 0810.0732](https://arxiv.org/html/0810.0732v1).
- **Green (2026)** says a careful analysis of Behrend's construction allows any c > 2√(2 log 2) ≈ 2.355 in r_3(N) ≥ N·e^{−c√log N} for N large [PROVEN] — [Green JLMS 2026](https://doi.org/10.1112/jlms.70483).
- **How Behrend works:** a sphere is strictly convex, so a line meets it in at most two points and it contains no 3-AP; Elkin summarizes this [PROVEN] — [Elkin intro](https://arxiv.org/pdf/0801.4310). Moser criticized the method on two counts [PROVEN, as a remark] — [Moser](https://doi.org/10.4153/CJM-1953-027-0):
  - the set depends on n (the n = 1000 set may be unrelated to the n = 1001 set);
  - the argument uses Dirichlet's drawer (pigeonhole) principle, so it is not constructive.
- **Parametrized Behrend:** for all integers N, D ≥ 1, r_3(N) ≫ D·N·2^{−D}·N^{−2/D}; choosing D ≈ √(2 log₂ N) gives the classical bound [PROVEN] — [Hunter v1, Prop. 1.2](https://arxiv.org/pdf/2401.16106v1).
- **Moser 1953**, "On non-averaging sets of integers", Canad. J. Math. 5 (1953), starting p. 245, received 16 Oct 1951, revised 16 Jul 1952, DOI 10.4153/CJM-1953-027-0 — [Moser](https://doi.org/10.4153/CJM-1953-027-0). He defines an explicit infinite sequence R with no 3-AP, with counting function v*(n) > n^{1−c/√(log n)} for a fixed c [PROVEN]. My paraphrase of the rules:
  - write x in decimal and group its digits from the right into brackets of lengths 1, 2, 3, …;
  - the leading digit of x is 1;
  - the lowest digit of each of the first r−2 brackets is 0, so two elements can be averaged bracket by bracket with no borrow;
  - the number formed by the top two brackets, minus the leading 1, equals the sum of the squares of the numbers in the first r−2 brackets.
- **Moser's proof** is strict convexity of x ↦ x². The "radius" of a Behrend sphere is stored in the high digits of the number itself. Moser counts 10^{(r−2)(r−3)/2} elements with r brackets.
- **Moser's constant** was not optimized; Moser says base 2 and finer inequalities would improve it. The OCR of his final display reads like 10^{log n − 9√(2 log n)} (base-10 logs), possibly with a lost factor of 1/2 [UNVERIFIED exact constant] — [Moser](https://doi.org/10.4153/CJM-1953-027-0).
- **Moser's other remarks:** R is not maximal (1 can be adjoined, for example), but adjoining elements improves the bound only by an ε in the constant. The terms of R eventually become smaller than those of Szekeres's greedy sequence, so R is eventually denser [PROVEN] — [Moser](https://doi.org/10.4153/CJM-1953-027-0).
- **Elkin (2008) on Moser:** Moser's bound is "slightly weaker" than Behrend's and does not use pigeonhole. Moser's result is the best lower bound obtained without pigeonhole [PROVEN as of 2008] — [Elkin intro](https://arxiv.org/pdf/0801.4310).
- **Moser in practice:** Gasarch–Glenn–Kruskal's implementation of Moser's "block method" has an empirical constant c ≈ 4.3 in n^{1−c/√lg n}. Their sphere method has c ≈ 2.54 [HEURISTIC/empirical] — [Gasarch et al. 2025](https://arxiv.org/html/2501.01634v1).
- **Context for k-APs** (scope 04):
  - Rankin 1960/61, Proc. Roy. Soc. Edinburgh A 65, 332–344, extended Behrend to k-APs with exponent (log N)^{1/⌈log₂ k⌉} — [Hunter v1 refs and §5.2](https://arxiv.org/pdf/2401.16106v1); [Peluse 2025 survey](https://arxiv.org/html/2509.22962).
  - Salem–Spencer have a k-AP paper: Nieuw Arch. Wiskd. (2) 23 (1950) 133–143 — [EHPS refs](https://arxiv.org/pdf/2406.12290).
- **Elkin:** arXiv 0801.4310 v1 (28 Jan 2008); SODA '10, pp. 886–905 [Hunter refs](https://arxiv.org/pdf/2401.16106v1); Israel J. Math. 184 (2011) 93–128 [EHPS refs](https://arxiv.org/pdf/2406.12290). Main result: r_3(n) = Ω(n·log^{1/4} n / 2^{2√2·√(log₂ n)}), a Θ(√log n) gain over Behrend [PROVEN] — [Elkin abstract](https://arxiv.org/abs/0801.4310).
  - Method: replace the sphere by a thin annulus and find a large *convexly independent* subset of its lattice points. Wider annuli hold more points but a smaller convexly independent fraction; he takes the largest width for which a constant fraction survives.
  - It still uses pigeonhole. Elkin hoped to remove it and expected the technique to improve Rankin — [Elkin intro](https://arxiv.org/pdf/0801.4310).
- **Green–Wolf:** arXiv 0810.0732 (5 Oct 2008); published in *Additive Number Theory* (Festschrift for M. B. Nathanson), Springer 2010, pp. 141–144 [EHPS refs](https://arxiv.org/pdf/2406.12290). The method [PROVEN] — [Green–Wolf](https://arxiv.org/html/0810.0732v1):
  - map n ↦ θn + α (mod 1) into the torus T^d, with θ and α random;
  - take the region S(r) = {x ∈ [0,1/2]^d : r − δ ≤ ‖x‖₂ ≤ r};
  - the parallelogram law forces any 3-AP inside the shell to have a tiny step;
  - an expected-count-and-delete argument with δ = c√d·N^{−2/d} gives |A| ≥ c√d·2^{−d}·N^{1−2/d};
  - d = ⌈√(2 log₂ N)⌉ recovers Elkin's bound.
- **Green–Wolf's own comments:** the only advantage of their proof is brevity, and Elkin's argument is more constructive — [Green–Wolf](https://arxiv.org/html/0810.0732v1).
- **O'Bryant:** arXiv 0811.3057 (v1 19 Nov 2008, v3 21 Jun 2010); Electron. J. Combin. 18 (2011) P59 [PROVEN] — [O'Bryant](https://arxiv.org/abs/0811.3057). With log = log₂ and N sufficiently large:
  - r_3(N) > N·(√360/(e·π^{3/2}) − ε)·(2 log N)^{1/4}·4^{−√(2 log N)}. The constant is ≈ 1.25352 (own arithmetic), and 4^{−√(2 log₂ N)} = 2^{−2√2√(log₂ N)}.
  - For general k, with n = ⌈log₂ k⌉: r_k(N) > C·N·2^{−n·2^{(n−1)/2}·(log N)^{1/n} + (1/(2n))·log log N}.
  - Arithmetic progressions are handled as a special case of polynomial progressions.
- **Hunter's summary of the state before 2024:** the best-known r_k lower bounds are O'Bryant's, which refine Rankin within the Green–Wolf framework — [Hunter v1 §5.2](https://arxiv.org/pdf/2401.16106v1).

### Inferences
- **Two nested classical constructions** [PROVEN, elementary, own observation]: two numbers with the same digit multiset have the same digit sum of squares. So every Salem–Spencer set lies on a single Behrend sphere: Salem–Spencer is Behrend plus an extra restriction, which helps explain why it is weaker.
- **Anatomy of the constant 2√2** [HEURISTIC; consistent with Green–Wolf and with Hunter's Prop. 1.2]: the total loss in bits is n·log₂(1/e) + (2/n)·log₂ N + O(log n).
  - The first term is the per-coordinate density loss, e = 1/2 for "no carries".
  - The second is the shell width: the convexity gap is quadratic, δ ≈ N^{−1/n} forces a shell of relative width δ², and that costs N^{−2/n}.
  - Minimizing at n = √(2 log₂ N/log₂(1/e)) gives 2√(2 log₂(1/e)·log₂ N).
- **In natural logs:** Behrend gives r_3(N) ≫ N·exp(−2√(2 ln 2·ln N))·(ln N)^{−1/4}; Elkin and O'Bryant give (ln N)^{+1/4} instead.
- **Moser vs pigeonhole** [HEURISTIC]: Moser's construction is "explicit" in a strong sense — one infinite set for all n. Behrend's pigeonhole step (picking the most popular sphere) is computationally trivial, about poly(N) time. So "non-constructive" here means "not given by a formula and not nested", not "not computable".

### Gaps
- I did not read the Salem–Spencer and Behrend PNAS originals. The exact original statements rest on Moser's quotation, with partly garbled OCR, and on later papers. Whether Behrend's paper itself contains the (log N)^{−1/4} refinement is unverified.
- Moser's exact explicit constant is uncertain (OCR ambiguity, a factor 9 vs 9/2), and his end page (often given as 252) was not seen.
- Erdős–Turán's exact 1936 statement was not read (scope 01).
- O'Bryant's EJC version may differ in constants from arXiv v3; only the arXiv abstract was read.

---

## Q2. Elsholtz–Hunter–Proske–Sauermann (2024): the new constant, the method, follow-ups 2024–2026, and consequences

### Takeaway
The current record, with no improvement found up to 2026-11-29:

> r_3(N) ≥ N·2^{−(C+o(1))√(log₂ N)}, C = 2√(log₂(24/7)) ≈ 2.6665 (natural log: c = 2√(ln(24/7)) ≈ 2.2200).

This is EHPS, arXiv 2406.12290 (18 Jun 2024), the first change to Behrend's leading constant in 78 years. It merged the Elsholtz–Proske–Sauermann F_p^n paper (arXiv 2401.12802, 23 Jan 2024) with Hunter's integer paper (arXiv 2401.16106, 29 Jan 2024, C ≈ 2.7056). The idea:

- **Building block:** a 2-D set T ⊂ T² of measure 7/24 − ε > 1/4 = (1/2)², carrying a "convexity potential" f that tolerates wrap-around modulo 1.
- **Slicing:** take thin level sets of f summed over the (n/2)-fold product T^{n/2}.
- **Embedding:** pull back to Z_{m_1}×⋯×Z_{m_n}, a cyclic group via CRT, or directly from [N] by a random map into the torus.

Consequences:
- F_p^n: r_3(F_p^n) ≥ (cp)^n for any c < √(7/24) ≈ 0.5401, the first improvement on c = 1/2 since the 1940s.
- The same bound holds for all finite abelian groups, Z_N included.
- r_4(N) automatically inherits the new bound.
- For k ≥ 5 there is only a sketched (1 − η)c_k improvement from Hunter.

The best explicit lower-order factor stated with the new constant is 1/(10⁹·(log₂ N)^{3/2}). It was never optimized.

### Cited Findings
- **Timeline** [PROVEN]:
  - Elsholtz–Proske–Sauermann, "New lower bounds for three-term progression free sets in F_p^n", arXiv 2401.12802 v1, 23 Jan 2024 — [EPS](https://arxiv.org/abs/2401.12802). For fixed m ≥ 2 and large n they build 3-AP-free sets of size (cm)^n in Z_m^n with an absolute c > 1/2 (c = 0.54). They use a set S ⊂ Z_m² of size ≥ (7/24)m² with a "reducibility" property that lets S, which itself contains progressions, lift to Z_m^n.
  - Hunter, "New lower bounds for r_3(N)", arXiv 2401.16106: v1 29 Jan 2024, v2 30 Jan 2024 (typos in the proof of Prop. 1.3), v3 2 Jul 2024 (notes the merge) — [Hunter abs](https://arxiv.org/abs/2401.16106).
  - EHPS, arXiv 2406.12290 v1, 18 Jun 2024, 15 pp., replaces both manuscripts; only v1 is listed and there is no journal reference on arXiv — [EHPS abs](https://arxiv.org/abs/2406.12290).
- **Publication status:**
  - Green's JLMS paper (received 28 Nov 2025, accepted 9 Jan 2026) still cites EHPS as arXiv:2406.12290 [PROVEN] — [Green JLMS](https://doi.org/10.1112/jlms.70483).
  - A search-engine summary claimed EHPS is "forthcoming in Duke Mathematical Journal" [UNVERIFIED; a targeted search found no confirmation].
- **Hunter v1, Theorem 1** [PROVEN, preprint] — [Hunter v1 PDF](https://arxiv.org/pdf/2401.16106v1):
  - statement: r_3(N) ≥ N·2^{−(c+o(1))·2√2·√(log₂ N)} with c = √(log₂√(32/9)) ≈ 0.9567, i.e. C ≈ 2.7056;
  - it uses a building block of density 9/32 and notes that √(9/32) > 0.53 > 1/2;
  - Remark 1.1: 9/32 is not best possible, 7/24 is reachable with EPS's set T, and "it seems likely that neither constant is optimal".
- **EHPS Theorem 1.1** [PROVEN, preprint] — [EHPS PDF/HTML](https://arxiv.org/html/2406.12290v1):
  - statement: r_3(N) ≥ N·2^{−(C+o(1))√(log₂ N)} with C = 2√(log₂(24/7)) < 2√2, numerically 2.828 → 2.667;
  - the paper calls this the first improvement to Behrend's bound beyond the o(1) term, showing the classical bound is not tight;
  - it notes that Elkin (2010) and Green–Wolf had improved only the o(1) term.
- **EHPS Theorem 1.2** [PROVEN, preprint]: there is c > 1/2 such that for every prime p and every n large in terms of p, r_3(F_p^n) ≥ (cp)^n. The proof allows any c < √(7/24) ≈ 0.5401, for example c = 0.54 — [EHPS](https://arxiv.org/pdf/2406.12290).
- **EHPS Theorem 1.3 / Prop. 3.1** [PROVEN, preprint]: for 2 ≤ m_i ≤ m, r_3(Z_{m_1}×⋯×Z_{m_n}) ≥ (7/24)^{n/2}/(10⁶·m²·n³)·m_1⋯m_n. For even n the constant 10⁵ suffices. Fact 3.2: r_3(G) ≥ r_3(G×H)/|H| — [EHPS §3](https://arxiv.org/pdf/2406.12290).
- **Key Proposition 2.1:** for 0 < δ there is S ⊂ [0,1)^n with μ(S) ≥ 10^{−5}·δ²·n^{−3}·(7/24)^{n/2} such that x + z ≡ 2y (mod 1) with x, y, z ∈ S forces |x_i − z_i| < δ for every i [PROVEN, preprint] — [EHPS §2](https://arxiv.org/pdf/2406.12290).
  - Why the coordinates of x − z and not x − y: for n large, any set this large contains x, y, z with x + z ≡ 2y (mod 1) but x + z ≠ 2y, and even triples with x = z ≠ y. The analogous statement for x − y is false.
- **Key Proposition 2.2:** there is T ⊂ [0,1)² with μ(T) ≥ 7/24 − ε and a function f: T → [0, 100/ε²] such that x + z ≡ 2y (mod 1) implies f(x) + f(z) ≥ 2f(y) + (x₁−z₁)² + (x₂−z₂)².
  - S is a "slice" of T^{n/2}: the points where f(x₁,x₂) + ⋯ + f(x_{n−1},x_n) lies in a window of width δ²/2, chosen by pigeonhole.
  - Summing the inequality over pairs gives Σ(x_i − z_i)² < δ² — [EHPS §2](https://arxiv.org/pdf/2406.12290).
- **The building block T** (Definition 4.1, Figure 4.1) is a union of three polygons T₁, T₂, T₃ in [0,1)² — [EHPS §4](https://arxiv.org/pdf/2406.12290).
  - The "folded parabola" g(t) = t² on [0,1/2) and (t − 1/2)² on [1/2,1) satisfies g(t) = g(t′) whenever 2t ≡ 2t′ (mod 1).
  - Lemma 4.4: if x + z ≡ 2y (mod 1) in T, then y₁ + y₂ equals the average of x₁ + x₂ and z₁ + z₂, or that average minus 1/2. Wrap-around becomes a controlled shift.
  - The authors call the construction somewhat ad hoc and say 7/24 can plausibly be improved; the main novelty is the overall approach.
- **Recovering Behrend:** the weaker version with sphere shells inside [0,1/2)^n, where "mod 1" can be ignored, gives only (1/2)^{n+o(n)}. Hence Behrend's 2√2, via a Green–Wolf-type argument [PROVEN] — [EHPS §2](https://arxiv.org/html/2406.12290v1).
- **Deducing Theorem 1.1** [PROVEN, preprint] — [EHPS §3](https://arxiv.org/pdf/2406.12290):
  - take n even with n ≈ 2√(log₂ N/log₂(24/7)) and let p_1, …, p_n be the first n primes (p_n ≤ 100·n·log₂ n);
  - choose prime powers m_i with N/p ≤ Πm_i ≤ N and m_i < N^{1/n}·p_i, so Z_{m_1⋯m_n} ≅ ΠZ_{m_i}; this yields r_3(N) ≥ N·2^{−2√(log₂(24/7)·log₂ N)}/(10^{14}·(log₂ N)³·(log₂ log₂ N)³);
  - alternatively, the Green–Wolf map φ_{a,b}(x) = a + xb (mod 1), with b chosen so that no tb is near 0 for t ≤ N, gives r_3(N) ≥ N·(7/24)^{n/2}·N^{−2/n}/(10⁷n³) for every even n, hence r_3(N) ≥ N·2^{−2√(log₂(24/7)·log₂ N)}/(10⁹·(log₂ N)^{3/2}). The paper calls this a slightly better o(1) term.
- **Why 1/2 was a barrier in F_p^n** [PROVEN, as stated] — [EHPS §1](https://arxiv.org/pdf/2406.12290):
  - Behrend's and Salem–Spencer's F_p^n adaptations use only entries in {0,…,(p−1)/2}, which prevents wrap-around. So they cannot give more than ((p+1)/2)^n, and c = 1/2 was "a significant barrier".
  - The authors call beating it something of a surprise, and say it was a well-known open problem, discussed for instance on Ellenberg's 2016 blog after the Ellenberg–Gijswijt upper bound.
- **Gap in F_p^n:** the Ellenberg–Gijswijt upper bound r_3(F_p^n) ≤ (c_p·p)^n has c_p → 0.841… as p → ∞. EHPS cite Blasiak et al., Eq. (4.11), and quote "c ≈ 0.85" in words. So for large p the gap is [0.5401, 0.841] [PROVEN] — [EHPS §1](https://arxiv.org/pdf/2406.12290).
- **Why the integer transfer was not routine** [PROVEN as remarks] — [Hunter v1 §1.2](https://arxiv.org/pdf/2401.16106v1):
  - Carries: solved with Green–Wolf's torus variant. If N = p₁⋯p_D is square-free, Z/NZ ≅ ΠZ/p_iZ and addition is coordinate-wise.
  - Salem–Spencer-type finite-field tricks often do not transfer to Z. Elsholtz–Klahn–Lipnik (Des. Codes Cryptogr. 91 (2023) 1443–1452) built subsets of F_p^n of size ≫ (0.99p)^n with no 1000-term AP, with no integer analogue. Hunter writes that he had convinced himself that argument cannot be translated to Z, and promises comparable integer improvements by other techniques.
- **k ≥ 5 (and every k ≥ 3)** — [Hunter v1 §5.2](https://arxiv.org/pdf/2401.16106v1); [Kalai blog, 22 Jul 2024, comments](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/):
  - Hunter: a "routine adjustment" of O'Bryant's method, putting the 2-D block in the last bootstrapping stage, gives r_k(N) ≥ N·exp(−(1 − η)·c_k·(log N)^{p_k}) for an absolute η > 0, all k ≥ 3. Without a better block, 1 − η cannot be pushed to 1/10 even for large k.
  - He promises "Improved lower bounds for Szemerédi's theorem" (in preparation), with increasingly efficient blocks as k grows.
  - In the Kalai comments he mentions improving c_k to 0.99·c_k, and a different argument giving O(c_k/k^{1/5}) (an alternate proof for k ≥ 7, arbitrary gains as k → ∞).
  - [UNVERIFIED: no written proof found.] The promised paper is not among the 45 arXiv entries for author "Zach Hunter" as of 2026-11-29 — [arXiv API listing](http://export.arxiv.org/api/query?search_query=au:%22Zach%20Hunter%22&max_results=60&sortBy=submittedDate&sortOrder=descending).
- **Follow-up search, 2024–2026.** The Semantic Scholar citation graph of EHPS (24 citing works, retrieved 2026-11-29) contains no improvement of C = 2√(log₂(24/7)) or of √(7/24) [HEURISTIC, coverage caveat] — [Semantic Scholar API](https://api.semanticscholar.org/graph/v1/paper/arXiv:2406.12290/citations?fields=title,year,authors,externalIds,venue&limit=100). I read these abstracts:
  - Raghavan 2603.27045 — an upper bound, see Q4;
  - Hametner–Solymosi 2609.13972 and Hametner–Tyrrell 2606.12194 — see Q3;
  - Fox–Hunter 2606.02541 — van der Waerden numbers, no new r_k bound;
  - Hunter 2507.05231 — triangle removal, see Q6.
  - The others are known by title only: Sabatini 2611.14464, Korsky 2607.05823, Morris–Ortega–Rué 2607.17746, Cao 2609.31798, Kovács 2605.23437, Yekhanin 2610.19960, Kopelowitz–Korin–Roditty 2611.02821, Ghosal–Goenka–Keevash 2509.06935, Kelley–Lyu 2505.01587, Jaber–Liu–Lovett–Ostuni–Sawhney 2504.07006, Alman et al. 2404.16349, Führer–Taranchuk 2403.18611, and the Croot–Lev–Pach survey 2408.02328.
  - An extended web search for a 2026 improvement found none.
- **Reception:**
  - Kalai calls EHPS a major improvement and notes that Green's "100 open problems" already cites it — [Kalai blog](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/).
  - Peluse (BAMS 2025) says Behrend's lower bound was substantially improved for the first time — [Peluse, arXiv 2509.22962](https://arxiv.org/html/2509.22962).
  - Green (2026) calls the result quite surprising, describes it as a somewhat elaborate variation on Behrend's construction, and gives the value "≈ 2.218" for 2√(log(24/7)) — [Green JLMS](https://doi.org/10.1112/jlms.70483). My arithmetic gives 2.2200; see Contradictions.

### Inferences
- **Size of the gain** [HEURISTIC, own arithmetic]: over Behrend's main term the gain is 2^{(2√2 − 2√(log₂(24/7)))·√(log₂ N)} = 2^{0.1619·√(log₂ N)}. That is ≈2^{1.6} at log₂ N = 100 (N ≈ 10^{30}), ≈2^{5.1} at log₂ N = 10³, ≈2^{16.2} at 10⁴ and ≈2^{162} at 10⁶.
  - This is the "quasipolynomial improvement": a ratio of the form exp(c√log N), which tends to infinity but is N^{o(1)}.
- **Which bound is numerically best depends on N** [HEURISTIC, own computation from the stated formulas]:
  - EHPS's explicit (Green–Wolf variant) bound exceeds O'Bryant's explicit bound only for log₂ N ≳ 1.394×10⁵, i.e. N ≳ 10^{41 957}.
  - Below that, O'Bryant's explicit (Behrend-constant) formula is numerically larger. This is an artifact of the unoptimized 10⁹ and (log N)^{3/2} in EHPS.
- **Lower-order terms:** nobody seems to have combined EHPS with an Elkin-type annulus or O'Bryant-type optimization. The natural conjecture-level target would be N·2^{−C√(log₂ N)}·(log N)^{+a} with explicit constants [SPECULATION].
- **Consequence for k = 4** [PROVEN as an implication; "best known" is my inference]: O'Bryant's formula with n = ⌈log₂ 4⌉ = 2 has the same main term 2√2·√(log₂ N) as k = 3. O'Bryant's abstract says his bound improves on earlier ones for all k ≠ 4. So the best r_4 lower bound was in effect the r_3 bound, and since r_4 ≥ r_3, now r_4(N) ≥ N·2^{−(2√(log₂(24/7))+o(1))√(log₂ N)}. Lower bounds therefore cannot separate r_3 from r_4 at all (cross-link to file 04).
- **Direction of transfer reversed** [HEURISTIC]: the F_p^n model was popularized as a testbed for upper bounds in Z, and failed there because Ellenberg–Gijswijt power savings are impossible in Z. For lower bounds it worked in the opposite direction: EPS's finite-field block led to the integer record.

### Gaps
- Exact optimal 2-D block density is unknown (7/24 is "ad hoc"); no 3-D or higher blocks have been tried in print; the supremum of achievable efficiency is unknown.
- EHPS publication venue and status are unverified (the Duke claim).
- Hunter's k-AP paper is unpublished or unlocated; there is no published proof of the (1 − η)c_k claim.
- No optimized lower-order factor for the EHPS constant; no Elkin-type refinement.
- I did not read the full texts of the 2025–2026 citing papers (Sabatini, Korsky, Cao, Kovács, Yekhanin and others); a construction improvement hidden inside one of them cannot be excluded.
- There is no explicit (deterministic, formula-given) or nested/infinite-sequence version of EHPS. EHPS averages over a random shift a.

---

## Q3. Is there a barrier for sphere / convex-body / lattice constructions? Are there constructions of a fundamentally different type?

### Takeaway
I found **no published theorem** proving that Behrend-type (sphere, convex-body, lattice) constructions cannot beat N·exp(−c√log N). The only proven limits are:

- (a) the upper bounds on r_3 itself: Kelley–Meka 1/12, Bloom–Sisask 1/9, and a 2026 preprint by Raghavan claiming 1/6 up to a log log loss;
- (b) the trivial "half-range" barrier ((p+1)/2)^n for constructions with no wrap-around, which EHPS broke;
- (c) the fact that exactly 3-AP-free sets of positive measure do not exist in the torus, so only "separated" versions work.

Hunter gives a heuristic barrier: a fixed building block's efficiency cannot exceed what Ellenberg–Gijswijt allow in F_p^n. By my arithmetic that puts the constant this naive route can reach at roughly C ≈ 1.0–1.4 in base 2 — far below today's 2.667, and still of the √log shape.

Every known N^{1−o(1)} construction in Z is a convexity or level-set construction. The fundamentally different methods live elsewhere:
- product and computer-search constructions in F_3^n and F_5^n, which beat Behrend-type bounds exponentially there;
- "combinatorial degenerations" for other equations;
- communication-complexity-derived constructions for corners.

### Cited Findings
- **Half-range barrier** [PROVEN]: constructions using only entries in {0,…,(p−1)/2} cannot exceed ((p+1)/2)^n. EHPS break it by allowing wrap-around with a controlled potential — [EHPS §1–2](https://arxiv.org/pdf/2406.12290).
- **Torus obstruction** [PROVEN, as stated]: a set as large as in Prop. 2.1 must contain "fake" progressions mod 1. Hence the conclusion bounds |x_i − z_i| rather than demanding exact 3-AP-freeness in the torus — [EHPS §2](https://arxiv.org/pdf/2406.12290).
- **Hunter's "natural barrier"** (§5.1) [HEURISTIC, author's claim] — [Hunter v1 §5.1](https://arxiv.org/pdf/2401.16106v1):
  - Define the efficiency of a block S ⊂ T^t as μ(S)^{1/t}.
  - Beating 1/2 requires distinguishing the image of [N] from the image of F_2^D in the torus; otherwise one would "prove" the impossible r_3(F_2^D) > 1. His construction does this with the fractional map {·}.
  - Likewise, efficiency above 1 − c, where Ellenberg–Gijswijt give r_3(F_p^n) ≪ ((1−c)p)^n for all p with an absolute c, would require distinguishing the images of {0, 1/p, …}^D for every prime p.
  - So one cannot fix a specific building block but must use parametrized families or new ideas. There is then a natural barrier to proving r_3(N) ≥ N·2^{−2√2·γ·√(log₂ N)} for γ below a threshold set by 1/(1−c). The PDF text of the exact inequality is garbled.
- **Hunter's Theorem 2** [PROVEN, preprint] — [Hunter v1 §5.1](https://arxiv.org/pdf/2401.16106v1): the same argument also yields r_3(F_p^n) ≫_p n^{−2}·(√(7/24)·p)^n for each prime p ≥ 3. The exact displayed form is garbled in extraction [UNVERIFIED].
  - This is why the Ellenberg–Gijswijt bounds constrain fixed blocks.
- **Sphere-method tightness** [HEURISTIC/empirical]: Gasarch–Glenn–Kruskal find their analysis of the sphere method gives a reasonably tight upper bound on the sizes that method generates. Larger k with much smaller d is unlikely to improve the asymptotics — [Gasarch et al. 2025](https://arxiv.org/html/2501.01634v1).
- **Absolute barrier from upper bounds** [PROVEN]: Kelley–Meka r_3(N) ≤ N·exp(−c(log N)^{1/12}) (FOCS 2023); Bloom–Sisask exponent 1/9 (arXiv 2309.02353) — [EHPS §1](https://arxiv.org/pdf/2406.12290).
  - Raghavan, arXiv 2603.27045 (v1 27 Mar 2026, v3 15 May 2026), claims r_3(N) ≤ N·exp(−c(log N)^{1/6}(log log N)^{−1}) [UNVERIFIED, preprint] — [Raghavan](https://arxiv.org/abs/2603.27045).
  - So any construction in Z, Behrend-type or not, has exponent ≥ 1/9 (≥ 1/6 if Raghavan is right). The window for the true exponent of log(N/r_3(N)) is [1/9 or 1/6, 1/2].
- **Fixed products are never optimal** [PROVEN, preprint] — [Hametner–Tyrrell, arXiv 2606.12194](https://arxiv.org/abs/2606.12194): for any translation-invariant genus-one equation over F_q, every solution-free A ⊂ F_q^n can be beaten in some higher dimension m, with |B|^{1/m} > |A|^{1/n}. In particular no fixed cap set gives the optimal exponent through direct products alone.
- **Combinatorial degenerations** (fundamentally different, for other equations) [PROVEN, preprint] — [Hametner–Solymosi, arXiv 2609.13972](https://arxiv.org/abs/2609.13972):
  - a finite "certificate" is turned into large solution-free sets;
  - r_L(N) = Ω(N^{0.5608687}) for L = 3x + y − 2z − 2w (Green's Problem 16);
  - Ω_L(N^{1/2+ε_L}) for a family of four-variable forms, beating Ruzsa's N^{1/2−o(1)};
  - the greedy bound Ω_s(N^{1/(s−1)}) is never optimal for primitive translation-invariant forms;
  - nothing on 3-APs.
- **Non-Behrend constructions win in F_3^n and F_5^n** [PROVEN as cited] — [EHPS §1](https://arxiv.org/pdf/2406.12290):
  - F_3^n: 2.2202^{n−o(n)} (Romera-Paredes et al., Nature 625 (2024) 468–475, FunSearch, building on Calderbank–Fishburn, Edel and Tyrrell);
  - F_3^n: 2.2208^{n−o(n)} (Naslund, manuscript 2024, Shannon-capacity approach) [UNVERIFIED, unpublished];
  - F_5^n: (35^{1/3})^{n−o(n)} ≈ 3.271^n (Elsholtz–Lipnik–Siebenhofer, in Lipnik's 2023 TU Graz thesis).
  - Behrend-type constructions give only ((p+1)/2)^{n−o(n)}: 2^n and 3^n.
- **Other construction types in Z** [PROVEN/empirical] — [Gasarch et al. 2025](https://arxiv.org/html/2501.01634v1):
  - base 3: n^{log₃ 2};
  - base 5: n^{log₅ 3 − ε}, credited to Ruzsa;
  - the "thirds" method and backtracking, best at small n.
- **Elkin's structural view** [PROVEN]: Behrend uses convexity of the sphere, while Elkin uses large convexly independent subsets of an annulus — [Elkin intro](https://arxiv.org/pdf/0801.4310).

### Inferences
- **Numerical form of Hunter's barrier** [HEURISTIC, own arithmetic]:
  - a fixed block of efficiency e transfers to F_p^n for every p, so the sharpest reading is e ≤ inf_p c_p, which is stronger than Hunter's "1 − c";
  - if inf_p c_p = lim c_p ≈ 0.8414 (assuming c_p decreases in p, UNVERIFIED), then C ≥ 2√(2 log₂(1/0.8414)) ≈ 1.412 in base 2, ≈ 1.175 in natural logs;
  - with p = 3's 2.7552/3 ≈ 0.9184, the bound would be C ≈ 0.991 (natural 0.825);
  - either way the barrier sits far below today's 2.667 and still has the √log shape.
- **What it would take to beat √log** [SPECULATION]: in the loss formula n·log₂(1/e) + (2/n)·log₂ N, one would need either
  - efficiency e → 1 as n grows (impossible for fixed blocks by the Ellenberg–Gijswijt heuristic; not ruled out for growing families), or
  - a separation mechanism whose shell loss is ≪ N^{−2/n}, for example a linear rather than quadratic convexity gap, which smooth potentials cannot give.
  - Note also that a family with e → 1 would push C → 0 but not change the √log shape unless the dimension can also be pushed well beyond √log N.
- **Possible lattice-geometry barrier** [SPECULATION; theorem cited from memory, UNVERIFIED]: Andrews (1963)-type bounds say the number of lattice points on the boundary of a strictly convex body of volume V in R^n is O_n(V^{(n−1)/(n+1)}).
  - That would cap "strictly convex position" constructions in [0,d]^n at about d^{n−2+2/(n+1)}, i.e. essentially the same N^{−2/n} shell loss as Behrend.
  - Caveats: the dependence on n of the implied constant, which is decisive when n ≈ √log N, is unknown to me; 3-AP-freeness is far weaker than convex position; EHPS sets are not in convex position.
- **Finite-field lesson** [HEURISTIC]: in F_3^n and F_5^n, Behrend-type constructions are beaten exponentially by non-convex product constructions. This is evidence that convexity is not intrinsically optimal. The obstruction is transfer to Z, which Hunter considers impossible for at least one strong finite-field method.

### Gaps
- No paper found that formalizes "Behrend-type" and proves a limit; whether the Andrews / Bárány–Larman lattice-point literature has been applied to 3-AP constructions is unknown.
- No structural theorem that near-extremal 3-AP-free sets must be Behrend-like (scope 09).
- Whether "combinatorial degenerations" or tensor methods (Strassen/laser-method style) could give anything for 3-APs in Z: not studied anywhere that I found.

---

## Q4. Evidence on whether Behrend-type constructions are optimal (beliefs, shape matching, what is and is not known)

### Takeaway
Before 2024, at least some experts suspected that Behrend's *constant* was the truth. Green says so explicitly, and EHPS refuted it. The folklore belief that the *exponent* 1/2 is right (log(N/r_3(N)) ≍ √log N) is reported secondhand by Kalai; I found no formal, attributed conjecture. Since Kelley–Meka, the upper bound has Behrend's *shape*, exp(−c(log N)^β), but with β = 1/9 (refereed) or 1/6 (preprint) instead of 1/2. Consequently the constant c in N·exp(−c√log N) is known only to lie in [0, 2.2200]. Upper bounds with β < 1/2 give no positive lower bound on c, so even c = 0 (i.e. r_3 = N·exp(−o(√log N))) is not excluded.

### Cited Findings
- **Green (JLMS 2026)** on Behrend's constant 2√(2 log 2) ≈ 2.355: until very recently it was improved only in lower-order terms, and, in his words, "personally I might have speculated that this represents the truth". He found EHPS quite surprising [CONSENSUS-level testimony] — [Green JLMS](https://doi.org/10.1112/jlms.70483).
- **Kalai (2024):** a commonly held belief is that the true exponent is 1/2. He does not know whether people regarded Behrend's constant as the truth [CONSENSUS, secondhand] — [Kalai blog](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/).
- **Elkin (2008):** his result shows Behrend's construction is not optimal, in the lower-order sense [PROVEN] — [Elkin](https://arxiv.org/abs/0801.4310).
- **Shape matching:** EHPS say the Kelley–Meka and Bloom–Sisask upper bounds "match the shape" of Behrend's bound [PROVEN] — [EHPS §1](https://arxiv.org/pdf/2406.12290). Peluse says the same (BAMS 2025) — [Peluse](https://arxiv.org/html/2509.22962).
- **Builders' expectations:** EHPS expect 7/24 to be improvable, and Hunter thinks neither 9/32 nor 7/24 is optimal [HEURISTIC, authors' views] — [EHPS §2](https://arxiv.org/pdf/2406.12290); [Hunter v1 Remark 1.1](https://arxiv.org/pdf/2401.16106v1).
- **No power saving:** in Z one cannot hope for r_3(N) ≤ N^{1−γ} with fixed γ > 0, by Salem–Spencer and Behrend. In F_p^n, by contrast, there is a power saving [PROVEN] — [EHPS §1](https://arxiv.org/pdf/2406.12290).
- **Cross-link, file 14:** OpenAI's September 2026 preprint "Quasipolynomial Bounds for Arithmetic Progressions" contains no new lower-bound construction. For k = 3 the window recorded there is [1/6, 1/2] [cross-link; see file `14_openai_2026_quasipolynomial_preprint.md`, read-only].

### Inferences
- **Precision needed for Erdős #142** [HEURISTIC]: an asymptotic formula r_3(N) ~ f(N) needs multiplicative precision 1 + o(1). The lower-bound side now pins log(N/r_3(N)) only to within a constant factor *if* the exponent is 1/2 — and even that "if" is open. The problem asks for at least four levels of precision beyond today's knowledge:
  1. the exponent β;
  2. the constant c;
  3. the polylog factor;
  4. the constant factor.
- **Why the 2024 progress was possible** [HEURISTIC]: the recent constant improvements came from finite-field thinking (EPS) and from corner/NOF-protocol constructions, with Green 2021 and Hambardzumyan et al. 2023 cited by Hunter as part of a trend. Expert expectation lagged: the "obvious" Behrend constant survived 78 years mostly because few people tried to beat the half-range restriction, not because of a known obstruction.
- **Possible directions:** parametrized families of building blocks whose efficiency increases with dimension, as Hunter suggests for large k, could push C down, but the Ellenberg–Gijswijt heuristic caps fixed blocks [SPECULATION].

### Gaps
- No formal statement of the "exponent 1/2" conjecture with an author and date was located; Erdős's own view on the lower bound side is not covered here (scope 01/08b).
- No expert poll; Kalai's 2008 poll concerns upper bounds.
- Whether any researcher has conjectured an explicit value for c is unknown.

---

## Q5. Small-N performance: when do Behrend-type sets beat base-3 / greedy sets?

### Takeaway
At every N where r_3(N) is known exactly (N ≤ 186, with bounds to 250), Behrend-type sets are irrelevant: base-3-type, "thirds" and backtracking sets win. Gasarch–Glenn–Kruskal report that their tuned sphere variants beat every other method for 10⁹ ≤ n ≤ 10^{65}, the largest n they ran. They use centered digits and unions of adjacent sphere levels. My own exact counts of single-sphere constructions cross base-3 later:

- centered digits: ≈10^{13.5}–10^{14};
- Behrend's textbook corner-centered digits: ≈10^{16.5}.

Closed-form bounds cross over much later still, because their explicit constants are crude:
- O'Bryant's formula beats N^{log₃ 2} at N ≈ 10^{14.4}, though it is only claimed for large N;
- EHPS's explicit bound beats N^{log₃ 2} at N ≈ 10^{66} and beats O'Bryant's formula only at N ≈ 10^{41 957}.

### Cited Findings
- **Gasarch–Glenn–Kruskal, "Survey II"** (arXiv 2501.01634, 3 Jan 2025) [PROVEN for exact values; empirical for comparisons] — [Gasarch et al.](https://arxiv.org/html/2501.01634v1):
  - exact sz(n) = r_3(n) for 1 ≤ n ≤ 186, found by intelligent backtracking, and bounds for 187–250;
  - new lower bounds sz(204) ≥ 42, sz(227) ≥ 45, sz(233) ≥ 46;
  - earlier ones cited from Wroblewski: sz(194) ≥ 41, sz(209) ≥ 43, sz(215) ≥ 44, sz(239) ≥ 47, sz(247) ≥ 48;
  - history: Erdős–Turán n ≤ 21, Wagstaff n ≤ 52, Wroblewski n ≤ 150.
- **Their methods and exponents:**
  - base 3: n^{0.63};
  - base 5: n^{(log₅ 3)−ε} ≈ n^{0.68−ε}, credited to Ruzsa;
  - KD (Salem–Spencer type): n^{1−(1+ε)/lg lg n};
  - Block (Moser);
  - Sphere (Behrend): exponent 1 − 2√2/√lg n.
  - The extracted summary's formula for the block-method asymptotics was internally inconsistent [UNVERIFIED].
- **Their sphere implementation:**
  - digits {−d,…,d} in base 4d+1, where Behrend used {0,…,d} in base 2d+1;
  - optimization over k, d and the level s;
  - variants: SPHERE-NZ adds level s+1 restricted to nonzero digits; SPHERE-NN adds it with nonnegative digits; there are chains of levels s, …, s+k; SPHERE-FAR adds level 10s;
  - the data favor SPHERE-NZ — [Gasarch et al.](https://arxiv.org/html/2501.01634v1).
- **Their crossover claims:**
  - for 10⁹ ≤ n ≤ 10^{65} the sphere method beats every other method; they stopped at 10^{65} because the method became too slow, and suspect it stays best for all n ≥ 10⁹;
  - on their table either base 3 or sphere is best, with possible base-5 exceptions;
  - block beats KD from about 10^{90} on;
  - empirical constants in n^{1−c/√lg n}: sphere c ≈ 2.54; block ≈ 4.3, e.g. n = 10^{100} gives size 1.45×10^{76} with c ≈ 4.345;
  - [UNVERIFIED: the tables themselves, Appendix IV–VII, were not extracted] — [Gasarch et al.](https://arxiv.org/html/2501.01634v1).
- **Earlier paper:** Gasarch, Glenn and Kruskal, "Finding large 3-free sets I: the small n case" — [UMD PDF](https://www.cs.umd.edu/~kruskal/papers/threefree.pdf). The journal details (J. Comput. Syst. Sci., 2008) are from memory [UNVERIFIED].
- **Own computation** [exact sizes of explicit 3-AP-free sets, assuming my code is correct; not independently checked]. Columns:
  - base3 = exact count of x ∈ [0, N−1] with base-3 digits in {0,1};
  - plain = Behrend's textbook set, digits {0..d−1} in base 2d−1, (2d−1)^n ≤ N, best single sphere Σa_i² = k;
  - centered = digits {−e..e} in base 4e+1, which after shifting is the same box as plain with d = 2e+1, but with the sphere centered at the box center;
  - sizes computed by exact dynamic programming, except where marked "≈" (Gaussian peak estimate):

  | N | base3 | plain Behrend (n,d) | centered sphere (n,e) |
  |---|---|---|---|
  | 10^6 | 8 192 | 924 (12,2) | 1 920 (6,2) |
  | 10^9 | 524 288 | 71 680 (8,7) | 265 470 (8,3) |
  | 10^12 | 5.033e7 | 1.032e7 (9,11) | 3.872e7 (9,5) |
  | 10^13 | 2.013e8 | 6.380e7 (11,8) | 1.857e8 (8,10) |
  | 10^14 | 9.773e8 | 3.892e8 (10,13) | **1.468e9 (10,6)** |
  | 10^16 | 1.718e10 | 1.321e10 (13,9) | 4.874e10 (13,4) |
  | 10^17 | 6.872e10 | **8.680e10 (11,18)** | — |
  | 10^20 | 4.398e12 | 1.987e13 (11,33) | 7.729e13 (11,16) |
  | 10^30 | 9.223e18 | 4.686e21 (13,102) | — |
  | 10^65 | 1.307e41 | ≈3.64e52 (21,623) | — |
  | 10^100 | 1.646e63 | ≈3.19e84 (25,5000) | — |

  - Crossovers: centered sphere first beats base-3 between 10^{13} and 10^{14}; plain Behrend first beats it between 10^{16} and 10^{17}. At equal box size (N = 10^{14}, base 25), centering the sphere gives ≈3.8× more points.
- **Own computation — closed forms** [HEURISTIC]: values compared in log₂, with L = log₂ N:
  - O'Bryant's explicit formula exceeds N^{log₃ 2} at L ≈ 47.7 (N ≈ 2.3×10^{14}), but it is only asserted for sufficiently large N;
  - Behrend's bare main term N·2^{−2√2√L} exceeds N^{log₃ 2} at L ≈ 58.8;
  - EHPS's bare main term does so at L ≈ 52.7;
  - EHPS's explicit bound N·2^{−2√(log₂(24/7)·L)}/(10⁹L^{3/2}) does so at L ≈ 220.8 (N ≈ 10^{66.5}), and exceeds O'Bryant's explicit formula only at L ≈ 1.394×10⁵ (N ≈ 10^{41 957}).
- **Own computation — Moser:** with Moser's own count v*(n) > 10^{(r−2)(r−3)/2} for n < 10^{(r+1)(r+2)/2}, his crude bound first exceeds N^{log₃ 2} at r = 18, i.e. N ≈ 10^{190}. It is consistent with his statement that his sequence is *eventually* denser than the greedy one [HEURISTIC] — derived from [Moser](https://doi.org/10.4153/CJM-1953-027-0).
- **Code sketch** (Python 3.12 + numpy; full scripts were run from the session scratchpad and may not persist):

```python
def base3_count(N):                      # #x in [0,N-1] with base-3 digits in {0,1}
    M, ds = N - 1, []
    while M: ds.append(M % 3); M //= 3
    ds, c = ds[::-1], 0
    for i, t in enumerate(ds):
        rem = len(ds) - i - 1
        if t >= 1: c += 2**rem            # put 0 here, lower digits free
        if t == 2: return c + 2**rem      # put 1 here, lower digits free; 2 not allowed
    return c + 1                          # M itself has only digits 0/1
def peak(n, digits):                      # max_k #{a in digits^n : sum a_i^2 = k}
    import numpy as np
    dist = np.ones(1); sq = [a*a for a in digits]; m = max(sq)
    for _ in range(n):
        new = np.zeros(len(dist) + m)
        for s in sq: new[s:s+len(dist)] += dist
        dist = new
    return dist.max()
# plain Behrend: digits range(d) with (2d-1)**n <= N ; centered: range(-e, e+1) with (4e+1)**n <= N
```

### Inferences
- Any statement of the form "Behrend wins from N = X" must name the variant: centered vs corner-centered, single sphere vs union of levels, and how a partial top digit is used. My conservative single-sphere crossovers (10^{13.5}–10^{16.5}) are 4–7 orders of magnitude later than Gasarch et al.'s 10⁹. The difference is plausibly due to their unions of levels and finer packing, but I could not check it [HEURISTIC].
- Empirical "effective constants" at accessible N are misleading: sphere c ≈ 2.54 lies *below* both the asymptotic Behrend value 2.83 and EHPS's 2.667. Extrapolating constants from computable ranges, by humans or by AI search, is unreliable [HEURISTIC].
- The greedy set (the Stanley/Szekeres sequence, identical to the base-3 {0,1}-digit set when started from 0,1 [CONSENSUS]) is maximal but asymptotically poor. Moser's set is non-maximal but asymptotically far better — opposite properties.

### Gaps
- Gasarch et al.'s tables were not extracted, and their 10⁹ crossover was not reproduced.
- No one appears to have implemented an EHPS-type finite construction at concrete N (unknown).
- Greedy sequences from other seeds and random greedy constructions were not examined.
- My Gaussian approximations for 10^{65} and 10^{100} are estimates, not exact counts.

---

## Q6. Variants: Z_N, [N]^d, F_p^n for large p, consequences for k ≥ 4, Behrend (Ruzsa–Szemerédi) graphs and corners — brief

### Takeaway
EHPS's method is natively a statement about finite abelian groups, so Z_N inherits the new constant for every N. Integers enter either through special cyclic groups (CRT) or through the trivial embedding [⌈N/2⌉] ⊂ Z_N. F_p^n for large p gets (cp)^n with c < √(7/24) ≈ 0.5401, against the Ellenberg–Gijswijt ceiling 0.841. Small primes use other constructions. k = 4 inherits the new r_3 bound; k ≥ 5 has only Hunter's sketch. Ruzsa–Szemerédi-type graphs and triangle-removal lower bounds inherit improved exponents; Hunter (2025) improved the triangle-removal construction further using corner ideas. Corners saw "beat-Behrend's-constant" improvements first (2021–2023).

### Cited Findings
- **Z_N and general groups** [PROVEN, preprint] — [EHPS §1, §3](https://arxiv.org/pdf/2406.12290):
  - r_3(Z_{m_1}×⋯×Z_{m_n}) ≥ (7/24)^{n/2}/(10⁶m²n³)·Πm_i;
  - Fact 3.2: r_3(G) ≥ r_3(G×H)/|H|;
  - every 3-AP-free subset of Z_{m_1⋯m_n} gives one of {1,…,m_1⋯m_n};
  - EHPS recall that Brown–Buhler (1982) proved r_3(G) = o(|G|) for all finite abelian G.
- **Square-free N** [PROVEN, as remark]: if N = p₁⋯p_D is square-free, Z/NZ ≅ ΠZ/p_iZ and the construction runs coordinate-wise without carries — [Hunter v1 §1.2](https://arxiv.org/pdf/2401.16106v1).
- **Nondegeneracy subtlety:** Hunter requires every solution of 2y = x + z to be trivial, rather than only excluding three distinct points, and notes that the more common "distinct points" convention glosses over issues relevant to integers — [Hunter v1 footnote 4](https://arxiv.org/pdf/2401.16106v1).
- **F_p^n, large p** [PROVEN as cited] — [EHPS §1](https://arxiv.org/pdf/2406.12290):
  - classical ((p+1)/2)^{n−o(n)}, via Behrend (Tao–Vu Exercise 10.1.3; Alon, see Fox–Pham Lemma 17) or Salem–Spencer (Alon–Shpilka–Umans Thm 2.13);
  - the best o(n) term is due to Elsholtz–Pach (Des. Codes Cryptogr. 88 (2020) 2133–2170, Thm 3.10);
  - EHPS: (cp)^n for any c < √(7/24) and n ≥ n₀(p, c);
  - upper bound: Ellenberg–Gijswijt, with c_p → 0.841….
- **Z_m^n for any m ≥ 2:** (cm)^n with the same c — [EPS](https://arxiv.org/abs/2401.12802); [EHPS Thm 1.3](https://arxiv.org/pdf/2406.12290).
- **Z_4^n:** Croot–Lev–Pach upper bound 3.611^n — [EHPS §1](https://arxiv.org/pdf/2406.12290).
- **Small primes:** F_3^n 2.2202^n (FunSearch) and 2.2208^n (Naslund, manuscript); F_5^n ≈ 3.271^n — [EHPS §1](https://arxiv.org/pdf/2406.12290). Scope 06.
- **k ≥ 4:**
  - Hunter's (1 − η)·c_k claim for all k ≥ 3, his promised paper (not found), and his blog-comment claims of 0.99c_k and O(c_k/k^{1/5}) [UNVERIFIED] — [Hunter v1 §5.2](https://arxiv.org/pdf/2401.16106v1); [Kalai blog comments](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii/).
  - Elsholtz–Klahn–Lipnik (2023): ≫ (0.99p)^n subsets of F_p^n with no 1000-term AP, with no integer analogue — [Hunter v1 §1.2](https://arxiv.org/pdf/2401.16106v1).
- **Triangle removal** [PROVEN, preprint; formula UNVERIFIED] — [Hunter, arXiv 2507.05231](https://arxiv.org/abs/2507.05231), 7 Jul 2025: n-vertex graphs that need εn² edge deletions to become triangle-free but contain fewer than ε^{(C−o(1))·log₂(1/ε)}·n³ triangles.
  - The abstract (as summarized to me) gives C_new ≈ 1.6601, about twice the previous ≈0.830, and draws especially on the corners problem.
  - The closed form reported to me (1/(4 log₂(4/3)) ≈ 0.602) does not match 1.6601 = 4·log₂(4/3).
- **Corners** [PROVEN as cited]: improvements of the Behrend-derived constant for corner-free sets preceded EHPS:
  - Green, "Lower bounds for corner-free sets", N. Z. J. Math. 51 (2021);
  - Hambardzumyan–Pitassi–Sherif–Shirley–Shraibman, arXiv 2309.06554 (ExactlyN protocols for more than 3 players);
  - Hunter, "Corner-free sets via the torus", arXiv 2209.10012 (v1 20 Sep 2022, v2 24 Oct 2022), with slightly better constructions — [Hunter v1 refs](https://arxiv.org/pdf/2401.16106v1); [Hunter corners abs](https://arxiv.org/abs/2209.10012).
  - Linial–Shraibman 2021 is commonly credited as the first such improvement [UNVERIFIED; not fetched].
  - Corner upper bounds became quasi-polynomial: Jaber–Liu–Lovett–Ostuni–Sawhney, arXiv 2504.07006 — [Green JLMS §4](https://doi.org/10.1112/jlms.70483).
- **Applications** listed by EHPS: communication complexity (Chandra–Furst–Lipton 1983; Hambardzumyan et al.), and Lipmaa's 2012 sublinear pairing-based NIZK arguments built from progression-free sets — [EHPS §1, refs](https://arxiv.org/pdf/2406.12290). Matrix multiplication: Alman–Duan–Vassilevska Williams–Xu–Xu–Zhou, arXiv 2404.16349, cites EHPS — [Semantic Scholar list](https://api.semanticscholar.org/graph/v1/paper/arXiv:2406.12290/citations?fields=title,year,authors,externalIds,venue&limit=100).
- **Van der Waerden numbers:** Green–Wolf thought a modified Behrend example could not refute Graham's question on whether w(3,k) is polynomial in k — [Green–Wolf](https://arxiv.org/html/0810.0732v1). Later work did give superpolynomial lower bounds for w(3,k) by other randomized quadratic constructions:
  - Hunter improved Green's bound to k^{c·log k/log log k}, arXiv 2111.01099 — per the [arXiv listing summary](http://export.arxiv.org/api/query?search_query=au:%22Zach%20Hunter%22&max_results=60&sortBy=submittedDate&sortOrder=descending) [UNVERIFIED details];
  - Cao 2026 (arXiv 2609.31798) and Fox–Hunter 2026 (arXiv 2606.02541, w(k;3) super-exponential) continue the line — [Fox–Hunter abs](https://arxiv.org/abs/2606.02541).

### Inferences
- **Z_N for every N** [PROVEN, elementary, own derivation]: if A ⊂ [0, ⌈N/2⌉−1] is 3-AP-free in Z, it is 3-AP-free in Z_N, because x + z and 2y are both < N. So r_3(Z_N) ≥ r_3(⌈N/2⌉) ≥ N·2^{−(2√(log₂(24/7))+o(1))√(log₂ N)} for every N.
- **[N]^d** [HEURISTIC, own sketch, uniformity in d not checked]: the linear map a ↦ Σ a_i(2N−1)^{i−1} is injective on differences from [N]^d. Pulling back translates of a 3-AP-free interval set and averaging should give r_3([N]^d) ≥ N^d·2^{−(C+o(1))√(d·log₂ N)} as d·log N → ∞. No source checked.
- **Ruzsa–Szemerédi graphs:** the construction from a 3-AP-free A ⊂ [n] gives graphs on O(n) vertices with n|A| edges, each edge in exactly one triangle [CONSENSUS]. Any improvement of C transfers to the exponent.
  - My naive translation: if ε ≈ |A|/n = 2^{−C√(log₂ n)}, the triangle density is ≈ ε^{1+(1/C²)·log₂(1/ε)}. That gives 1/8 for Behrend and ≈0.1406 for EHPS — numbers that do not match Hunter's 0.830 → 1.660, so a different normalization must be in use [UNVERIFIED].

### Gaps
- r_3(Z_N) for prime N beyond the trivial embedding: is there anything better than r_3(⌈N/2⌉)? Not checked.
- [N]^d literature not searched.
- Whether EHPS combined with Green's corner ideas improves corner-free sets further: unknown.
- Exact corner constants of Linial–Shraibman, Green and Hunter: not fetched.

---

## Gaps, holes and blindspots
- I did not read the 1942 Salem–Spencer and 1946 Behrend PNAS originals. Their exact statements come from Moser's 1953 quotation, with OCR garbling, and from later papers.
- Whether Behrend's own paper contains the (log N)^{−1/4} factor is unverified.
- Moser's explicit constant is uncertain (OCR "9" vs "9/2"), and his end page was not seen.
- No published barrier theorem for convex / sphere / lattice constructions was found. The Andrews-type lattice-point barrier idea is my speculation from memory.
- Hunter's barrier depends on which Ellenberg–Gijswijt constant applies (inf over p vs "absolute"); the monotonicity of c_p in p is unverified.
- The optimal 2-D building block density (7/24?) is unknown; higher-dimensional blocks are untried in print; the supremum of achievable efficiency is unknown.
- No optimized lower-order factor exists for the EHPS constant (best stated: 1/(10⁹(log₂ N)^{3/2})); there is no Elkin/O'Bryant-style refinement.
- EHPS's journal status: unverified (Duke claim unconfirmed; still arXiv-only in Green's Jan-2026-accepted paper).
- Hunter's "Improved lower bounds for Szemerédi's theorem" was not found. The (1 − η)c_k, 0.99c_k and O(c_k/k^{1/5}) claims have no written proof that I located.
- The 2025–2026 citing papers (Sabatini, Korsky, Cao, Kovács, Yekhanin, Kopelowitz et al., Ghosal–Goenka–Keevash, Kelley–Lyu, Morris–Ortega–Rué) were read by title only; a hidden construction improvement cannot be excluded.
- Semantic Scholar citation coverage may be incomplete; papers improving the constant without citing EHPS are implausible but possible.
- Gasarch et al.'s 10⁹ crossover was not reproduced; their tables (Appendix IV–VII) were not extracted.
- My computations are single-sphere only and unreviewed; the 10^{65} and 10^{100} values are Gaussian approximations.
- No explicit (formula-given) or nested infinite-sequence construction achieving Behrend's constant, let alone EHPS's, was identified. Moser's is the only infinite-sequence construction covered, with a worse constant.
- Whether "best without pigeonhole = Moser" (Elkin 2008) is still true in 2026 was not checked.
- No literature check for r_3([N]^d), or for prime-order Z_p beyond r_3(⌈p/2⌉).
- No formal, attributed "exponent 1/2" conjecture was located. No expert estimate of the true constant c exists; c is known only to lie in [0, 2.2200] in natural-log normalization.
- There is no structure theorem saying near-extremal sets are Behrend-like (scope 09); a qualitatively different extremal shape is not excluded.
- The two definitions of "3-AP-free" (distinct points vs only trivial solutions) differ in groups with 2-torsion; I did not audit which convention each cited group result uses.
- Raghavan's 1/6 upper bound (a preprint) is unrefereed; the true window may be [1/9, 1/2].
- Corner constants (Linial–Shraibman, Green, Hunter) and the triangle-removal constant normalization are not verified.

## Contradictions / disputed points
- **2.667 vs 2.218/2.220 is not a real conflict.** It is the base-2 vs natural-log normalization: C₂ = 2√(log₂(24/7)) ≈ 2.6665 and c_nat = 2√(ln(24/7)) ≈ 2.2200. An AI search summary presented them as conflicting.
- **Green's numerical value:** Green (JLMS 2026) writes 2√(log(24/7)) "≈ 2.218". My arithmetic gives 2.22004. This is a minor numerical slip or rounding issue in a refereed survey [own computation].
- **Kalai's phrasing:** Kalai writes that EHPS give r_3(Z_m^n) ≥ (cm)^n "with c > 0.54". EHPS actually allow any c < √(7/24) ≈ 0.54006, and give c = 0.54 as an example. "c > 0.54" overstates it slightly.
- **An AI search summary** said "EPS reached c = 7/24 for Z_m^n". That is wrong: 7/24 is the 2-D block density, and c = √(7/24) ≈ 0.540.
- **pdftotext of the EHPS PDF** drops the √ signs, producing "any c < 7/24, for example c = 0.54", which is nonsense since 0.54 > 0.29. Other models reading PDFs mechanically may inherit this error.
- **Small-N crossover:** Gasarch et al. report sphere methods best from 10⁹; my single-sphere exact counts cross base-3 only at 10^{13.5} (centered) or 10^{16.5} (corner-centered). This is unresolved; the likely cause is variant differences.
- **Moser's density:** a Wikipedia-derived snippet says Moser's infinite sequence achieves "the same asymptotic density as Behrend's construction". Elkin says "slightly weaker". Moser's own constant is unoptimized, and Gasarch et al. find an empirical c of 4.3 vs 2.54. "Same density" is true only for the shape n^{1−c/√log n}, not for the constant.
- **Block-method constant:** the AI summary of Gasarch et al. gave n^{1−3.5√2/√lg n} "≈ n^{1−4.2/√lg n}". This is internally inconsistent (3.5√2 ≈ 4.95) and unverified.
- **Triangle removal:** the closed form summarized for Hunter 2507.05231 (1/(4 log₂(4/3)) ≈ 0.602) disagrees with the stated numeric 1.6601 = 4 log₂(4/3), and my naive Behrend→RS translation gives exponent 1/C² (0.125 for Behrend), a different normalization. Unresolved.
- **Elkin's dates:** arXiv 2008, SODA 2010, Israel J. Math. 2011. EHPS say "In 2010, Elkin"; Kalai says "Elkin (2008)".
- **Rankin's exponent:** Elkin's blog comment gave Rankin's exponent as 1/(k(k−1)). Hunter corrected it to 1/⌈log₂ k⌉, which is consistent with O'Bryant's formula.
- **Behrend's statement:** his own form is n^{1−(2√(2 log 2)+ε)/√log n}; the refined (log N)^{−1/4} form is attributed to him by Elkin and EHPS. This is a provenance question, not a mathematical conflict.
- **"Best current lower bound" depends on N:** asymptotically it is EHPS. With stated explicit constants, O'Bryant's Behrend-constant formula is larger for log₂ N ≲ 1.39×10⁵. This is a dilemma for anyone quoting "the best bound" at a specific N.
- **"Constructive":** Moser and Elkin call pigeonhole non-constructive, yet the popular-sphere choice is algorithmically trivial. Both senses appear in the literature.

## Weird, opposite and distorted angles in this scope
- **Same title twice:** Salem–Spencer (PNAS 1942) and Behrend (PNAS 1946) have the same title, "On sets of integers which contain no three terms in arithmetical progression". This is a trap for citation matching, OCR and AI retrieval.
- **Nested constructions:** Salem–Spencer sets sit inside Behrend spheres (same digit multiset implies same sum of squares). The two "rival" classical constructions are nested.
- **The barrier was a chosen restriction:** the 78-year "barrier" (only half of each coordinate, to avoid wrap-around) was a self-imposed design choice. EHPS won by deliberately allowing the wrap-around Behrend avoided, and absorbing it into a folded potential g(t) whose wrap-around becomes a controlled −1/2 shift.
- **Measure zero vs positive measure:** in the continuous torus, exactly 3-AP-free sets of positive measure do not exist, yet the δ-separated version has measure ≈ (7/24)^{n/2}δ². The continuous analogue is degenerate and the quantitative version is everything.
- **The finite-field model worked backwards:** it failed as a model for upper bounds (Ellenberg–Gijswijt power savings are impossible in Z) and then succeeded as a model for lower bounds.
- **An invisible improvement:** the EHPS gain over Behrend's main term is only ≈3× at N ≈ 10^{30}. With the published explicit constants, EHPS's bound overtakes O'Bryant's only at N ≈ 10^{41 957}. The improvement is real and also invisible at every physically meaningful scale.
- **Uncanny-valley constants:** at computable N, the sphere method's empirical constant (≈2.54) is better than both the asymptotic Behrend value (2.83) and the asymptotic record (2.667). Finite-N data look like improvements that are not asymptotic.
- **Placement matters more than the asymptotic constant at finite N:** centering the sphere at the box center rather than the corner gives ≈4× more points at N = 10^{14}, with the same asymptotics.
- **Moser's sequence** starts with absurdly large numbers (100000, 1000100100, …), is visibly non-maximal (1 can be added), and becomes denser than the greedy sequence only around N ≈ 10^{190} by his crude count. It is still the most "explicit" construction of the right shape.
- **Opposite properties:** the greedy (base-3) set is maximal but asymptotically poor; Moser's set is non-maximal but asymptotically far better.
- **Testimony that failed:** Green writes that he might have speculated Behrend's constant was the truth, and it fell in 2024. Green–Wolf doubted that Behrend-type ideas could refute Graham's w(3,k) question, and later quadratic or random constructions did produce superpolynomial w(3,k) bounds (details UNVERIFIED). Expert intuition about constructions has a poor track record here.
- **Exponent vs constant:** the decisive open question is the exponent (1/9 or 1/6 vs 1/2), not the constant. Improving 2.828 → 2.667 is a qualitatively different kind of progress. Erdős #142's "asymptotic formula" sits at least four precision levels beyond both.
- **c could be zero:** nothing proven excludes r_3(N) = N·exp(−o(√log N)). The best-known c (2.22) could be infinitely far from optimal in ratio.
- **r_3 vs r_4:** for k = 4 the best-known construction is just a 3-AP-free set, so lower bounds are identical for r_3 and r_4. On the construction side, Erdős's question about whether r_3/r_4 → 0 is invisible.
- **AI distortion risk:** during this session, automated summaries mis-stated three things — c (7/24 vs √(7/24)), the Moser block constant, and the triangle-removal formula — and one claimed a Duke publication that I could not confirm. Lower-bound constants are exactly the kind of fact multi-model swarms can corrupt.
- **Cryptography:** progression-free sets feed into pairing-based NIZK arguments (Lipmaa 2012). Better constructions could in principle shrink cryptographic parameters — a practical life for a problem Erdős called probably unattackable [HEURISTIC].
- **"Nonsense-but-instructive" limit:** with an efficiency-1 block and polynomial shell loss, the same recipe would give r_3(N) ≥ N/(log N)^{O(1)}, which contradicts Kelley–Meka. Upper bounds therefore indirectly certify that perfectly efficient blocks cannot exist in this framework.

## Leads not followed (and why)
- **Salem–Spencer and Behrend PNAS originals:** PNAS PDF access was not attempted within the tool budget. Moser's verbatim quotation was used instead.
- **Rankin (1961) and Łaba–Lacey (2001):** k ≥ 4 is scope 04.
- **Kalai's 2008 post "Pushing Behrend Around" (on Elkin)** was not fetched; it is commentary only.
- **Corner constants:** Linial–Shraibman 2021 (arXiv ID not verified), Green NZJM 2021, Hunter 2209.10012 full text. Only a brief cross-link was in scope.
- **2025–2026 citing papers** were seen by title only (Sabatini 2611.14464, Korsky 2607.05823, Morris–Ortega–Rué 2607.17746, Cao 2609.31798, Kovács 2605.23437, Yekhanin 2610.19960, Kopelowitz–Korin–Roditty 2611.02821, Ghosal–Goenka–Keevash 2509.06935, Kelley–Lyu 2505.01587, Jaber et al. 2504.07006, Alman et al. 2404.16349, Führer–Taranchuk 2403.18611) — time and tool budget. Korsky (harmonic triples) and Sabatini (nonabelian groups) are the most promising for "Behrend-type in other settings".
- **arXiv 2606.04016**, "Witness-split + window-cardinality refinement for r_3(N)", surfaced in search. It looks computational (exact values) — scope 05 — and was not opened.
- **arXiv 2608.17365** ("A counting lemma for somewhat restricted 3-APs") and **2609.26619** (Fourier L¹ norm and convexly independent subsets) surfaced in a barrier search and were not read. The latter may bear on convexity-based constructions.
- **Gasarch et al. appendices (Tables 4–13):** the page is too long and extraction was partial.
- **Andrews (1963) and Bárány–Larman lattice-point theorems:** cited from memory and not checked; a possible barrier lead.
- **FunSearch / AlphaEvolve / Naslund cap-set constructions:** scope 05/06.
- **Elsholtz–Pach 2020 (o(n) term in F_p^n) and Elsholtz–Klahn–Lipnik 2023 (long APs in Z_m^n):** cited via EHPS and Hunter only.
- **Ellenberg's 2016 blog discussion of the 1/2 barrier:** commentary, not fetched.
- **OEIS A003002 and the erdosproblems forum:** scope 01/05/10.
- **Green's "100 open problems":** the exact problem number and wording for the Behrend constant were not retrieved; only the JLMS survey was read.
