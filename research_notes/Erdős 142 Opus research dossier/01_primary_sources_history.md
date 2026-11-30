# Erdős Problem #142: primary sources, exact wording, prizes, documentary trail, and the history of r_k(N)

> AI-assisted working document, not peer-reviewed. Prepared for the user by claude-opus-5-5 (researcher 01, "primary sources and history"), 2026-11-29 PT. "I" means that model. All erdosproblems.com pages were fetched 2026-11-29 PT (HTTP 200); the server stamps its recommended citation "accessed 2026-11-30" because its clock runs on UTC.

**Conventions.** Tags: [PROVEN] = a theorem with citation, or, for a documentary fact, text I read myself today in the primary source. [CONSENSUS], [HEURISTIC], [SPECULATION], [UNVERIFIED] as usual. Source tiers: **P** primary (author's own record, the official site, an archive scan), **S** reputable secondary, **W** weak (aggregator, unofficial copy). "k-AP" means a non-trivial k-term arithmetic progression (common difference ≠ 0). Copyright: the prose of Erdős and of erdosproblems.com is paraphrased. Only two short phrases are quoted, because their exact wording is the object of this research. Findings in the last four sections carry one of the ten classes from `00_user_playbook_standards.md`: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot.

**Method (so others can re-run it).** Site pages, the LaTeX source, the history and forum threads were fetched with curl and diffed locally. The external database came from `teorth/erdosproblems` (`data/problems.yaml`, main branch, fetched 2026-11-29). Erdős's papers came from the official Rényi archive (renyi.hu/~p_erdos). They were read by OCR (Firecrawl PDF parser) and, for Er81, by decoding the PDF content streams, because OCR dropped every numeral there (see Q1). The 1999 booklet was read from page images extracted from the PDF. Er97c was read in an online scan of the 1997 book. The Springer chapter page is cited instead of that unofficial copy.

---

## Q1. What exactly do [Er80, p.92], [Er81, p.4], [Er97c] and [Va99, 1.27] say?

### Takeaway
Only two of the four cited sources contain the "asymptotic formula" request with a prize. **Er81** offers **10 000 dollars** and calls the problem 'probably enormously difficult'. **Er97c** offers **$1000** for any asymptotic formula and adds 'probably unattackable at present'. **Er80** puts no prize on it: it calls an asymptotic formula very desirable and asks for reasonably good upper and lower bounds. **Va99** (posthumous, compiled by others) asks only for the order of magnitude. The citation "[Er81, p.4]" matches page 4 of the Rényi archive's re-typeset PDF, not the journal's pagination (pp. 25–42).

### Cited Findings

**Bibliography resolution (site LaTeX source).**
- The LaTeX page resolves the four keys as follows. [Er80]: Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. (1980), 89–115. [Er81]: Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica (1981), 25–42. [Er97c]: Erdős, *Some of my favorite problems and results*, The Mathematics of Paul Erdős I (1997), 47–67. [Va99]: Various, *Some of Paul's favorite problems*, booklet for the conference "Paul Erdős and his mathematics", Budapest, July 1999. [PROVEN, P] — [erdosproblems.com/latex/142](https://www.erdosproblems.com/latex/142)
- Fuller data for Er80: Ann. Discrete Math. **6** (1980), 89–115, in the proceedings *Combinatorial mathematics, optimal designs and their applications* (Proc. Sympos. Combin. Math. and Optimal Design). Rényi archive item 1980-03. The archive listing truncates the conference place; it is probably Colorado State Univ., Fort Collins, 1978 [UNVERIFIED]. — [Rényi archive list](https://www.renyi.hu/~p_erdos/Erdos.html), [scan](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- Fuller data for Er81: Combinatorica **1** (1981), no. 1, 25–42; MR 82k:05001; Zbl 486.05001; received 15 September 1979. Rényi item 1981-16 is a re-typeset version generated from DVI, with its own running heads numbered 1–22. [PROVEN, P] — [Rényi archive list](https://www.renyi.hu/~p_erdos/Erdos.html), [scan](https://www.renyi.hu/~p_erdos/1981-16.pdf)
- Fuller data for Er97c: Algorithms and Combinatorics **13**, Springer, Berlin 1997, eds. R. L. Graham and J. Nešetřil, pp. 47–67, DOI 10.1007/978-3-642-60408-9_3, Zbl 871.11004 (reviewer O. Ninnemann). The 2nd edition (2013, eds. Graham, Nešetřil, Butler) prints the chapter on pp. 51–70. [PROVEN, P/S] — [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-642-60408-9_3), [zbMATH review via EMIS](https://ftp.gwdg.de/pub/misc/EMIS/classics/Erdos/cit/87111004.htm), [2nd ed.](https://link.springer.com/book/10.1007/978-1-4614-7258-2)
- Er97c is posthumous. Erdős died on 20 Sept 1996, and the volume's In Memoriam note says the editors learned of it the week before the volumes went to press. So Er97c was written in 1996 or earlier. [PROVEN, W: read in an online preview copy of the book's front matter] — [Springer book page](https://link.springer.com/book/10.1007/978-3-642-60408-9)

**[Er80, p.92] — what it says (paraphrase).**
- Er80 §1 (pp. 90–92) defines r_k(n) as the *smallest* l such that any l integers in [1,n] contain a k-AP. That is the maximum size **plus one**, an off-by-one difference from the site's definition. It says Erdős and Turán had conjectured r_k(n) = o(n) more than 45 years earlier. The motivation given is the difficulty of bounding the van der Waerden function. [PROVEN, P] — [Er80 scan](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- Er80 p.91 says they first believed r_k(n) < n^{1−ε_k}, until Salem and Spencer showed r_3(n) > n^{1−ε}. Erdős says he grasped the real difficulty of the o(n) conjecture only after that result. He quotes Behrend and Roth: n·exp(−c₁(log n)^{1/2}) < r_3(n) < c₂n/log log n. He records that Yudin *stated without proof* (abstracts of a 1974 number-theory meeting in Vilnius) a bound r_3(n) < cn/log n. He calls Szemerédi's proof a masterpiece, and says he offered 1000 dollars for r_k(n) = o(n). [PROVEN, P] — [Er80 scan](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- **Er80 p.92** (the OCR page break falls just after the $1000 sentence) covers, in order:
  - Furstenberg's ergodic proof.
  - The reciprocal-sum conjecture (#3), with **3000 dollars**.
  - Then the #142 text: an asymptotic formula for r_k(n) would be very desirable, and Erdős would be very pleased to have reasonably good upper and lower bounds. **No prize is attached.**
  - Then **Szemerédi's** remark that one cannot even prove r_k(n)/r_{k+1}(n) → 0, adding that as far as Erdős knows this is unproved even for k = 3.
  - Then the finite version A_k (the maximal reciprocal sum of a k-AP-free set; Gerver: A_k ≥ (1+o(1)) k log k).
  [PROVEN, P] — [Er80 scan](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- Er80 **p.94** (the references to §1) carries the historical remark that, Erdős admits, cannot be fully documented. E. Rothe told him in 1944 that his wife Dr. Hildegard Ille had been given the problem of estimating r_k(n) by I. Schur at some point in the 1930s, so perhaps Schur conjectured r_k(n) = o(n) first. Green confirms the page: he cites it as Erdős [12, p.94], with [12] = Er80. [PROVEN, P + S] — [Er80 scan](https://www.renyi.hu/~p_erdos/1980-03.pdf); [Green 2026](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j)

**[Er81, p.4] — what it says.**
- In the archive PDF the page tree runs objects [395, 1, 4, 7, …]. Object 7 is the 4th page, and its running head reads "4 P. Erdős". Section II, *Problems in Combinatorial Number Theory*, starts on that page. So the site's "p.4" matches the archive file's own pagination. In the journal, the article runs pp. 25–42 and this page would be about p. 28 [HEURISTIC]. [PROVEN, P] — [Er81 scan](https://www.renyi.hu/~p_erdos/1981-16.pdf)
- Er81 Section II (paraphrase):
  - It uses the same "smallest l" definition of r_k(n).
  - Turán and Erdős conjectured, nearly 50 years before, that r_k(n) = o(n) for every k ≥ 3, and he offered **1000 dollars**. It then says **Szemerédi proved it in 1972** (sic), and mentions Furstenberg's and Furstenberg–Katznelson's work.
  - Little is known about the order of magnitude; it gives the Behrend and Roth bounds again.
  - It would be very desirable to improve them and if possible to get an asymptotic formula for r_3(n), and more generally for r_k(n). The problem is 'probably enormously difficult', and he offers **10 000 dollars** for such a formula.
  - In particular, is r_k(n) = o(n/(log n)^t) for every k and t?
  - Then: primes in AP (longest known run 17 terms, Weintraub), the reciprocal-sum conjecture, and **3000 dollars** for it.
  [PROVEN, P] — [Er81 scan](https://www.renyi.hu/~p_erdos/1981-16.pdf)
- **Extraction hazard.** An automatic PDF-to-text pass (Firecrawl) dropped every numeral from this file, so "I offer [ ] dollars" lost its amount. The roman text is set in Type 3 bitmap fonts. I recovered "10 000", "3000" and "1000" by decoding the content streams myself (the TJ string literals hold "(10)…(000)" and "(dollars)"). An agent that trusts plain extraction would wrongly conclude that the prize is missing. [PROVEN, P]

**[Er97c] — what it says (1st ed.).**
- The page before p.51 says the original conjecture was hoped to give better estimates for the van der Waerden numbers W(k). [PROVEN, P via scan] — [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-642-60408-9_3)
- **p.51** (paraphrase):
  - At first they thought r_k(n) < n^{1−ε}, but Salem and Spencer, some fifty years before, proved r_3(n) > n^{1−c/log log n}.
  - Behrend (1946) proved r_3(n) > n·exp(−c√log n), still the record.
  - Roth, forty years ago: r_3(n) ≤ cn/log log n. The current record is Heath-Brown and Szemerédi: r_3(n) ≤ n/(log n)^α, with α about 1/4 (the OCR is ambiguous between "~" and "≥").
  - He offers **$500** for r_3(n) < n/(log n)^c for every c, and **$1000 for any asymptotic formula for r_k(n)**, then: 'probably unattackable at present'.
  - In the early 70's he had offered $1000 for r_k(n)/n → 0.
  [PROVEN, P via scan] — [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-642-60408-9_3)
- **p.52**: the reciprocal-sum conjecture, now at **$5000**. Neither Szemerédi's nor Furstenberg's methods settle it. On the same page, the question of k *consecutive* primes in AP is called hopeless even for k = 3. [PROVEN, P via scan] — same source
- The site's phrase 'probably unattackable at present' therefore comes from Er97c p.51. Grammatically, the "This" in that sentence could cover both offers ($500 and $1000), not only the asymptotic formula. [PROVEN for the source; the reading is HEURISTIC]

**[Va99, 1.27] — what it says.**
- Section 1.4, *Arithmetic progressions*, item **1.27**, attributed "(Erdős, Turán)". It defines r_k(n) as the *maximum* size of a subset of {1,…,n} with no AP of length k, and asks for the **order of magnitude** of r_k(n). A bracketed note says Roth (k=3) and Szemerédi (all k) proved r_k(n) = o(n). **No prize.** [PROVEN, P] — [booklet scan](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf)
- Item **1.28** is the reciprocal-sum conjecture, also with no prize. A handwritten note on the cover says the booklet was created during the conference "Paul Erdős and his mathematics", Budapest, July 1999. [PROVEN, P] — same scan

**Earlier statements I found that the #142 page does not cite.**
- **Er57**, *Some unsolved problems*, Michigan Math. J. 4 (1957), 291–300. This is the write-up of a lecture given 16 Nov 1957 at Assumption University, Windsor. Problem 10 ends by saying that the true order of magnitude of r_3(n), and more generally of r_k(n), remains unknown. This is the **earliest print statement of the order-of-magnitude question** that I found. It defines r_k(n) over positive integers *less than n*. [PROVEN, P] — [Er57 scan](https://www.renyi.hu/~p_erdos/1957-13.pdf)
- **Er61**, *Some unsolved problems*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 6 (1961), 221–254, Problem 19, calls r_k(n) = o(n) for k > 3 a plausible conjecture that is still open. [PROVEN, P] — [Er61 scan](https://www.renyi.hu/~p_erdos/1961-22.pdf)

**Statement-fidelity table (variants of the "#142 object" across sources).** Status per `00_user_playbook_standards.md`; **user sign-off: pending** on every row.

| Source | What is asked | r_k convention | Prize | Fidelity note | Status |
|---|---|---|---|---|---|
| ET36 | estimate r(N) (k=3); r(N)=o(N) "probable" | max size in [1,N] | none | k-general o(N) **not** stated (Green 2026) | Match (k=3 only) |
| Er57 #10 | true order of magnitude of r_3, r_k unknown | integers < n | none | earliest order-of-magnitude wording found | Open |
| Er61 #19 | r_k(n)=o(n) for k>3 "plausible" | max ≤ n | none | first print of k-general conjecture (Green) | Match |
| Er80 p.92 | asymptotic formula "very desirable"; "reasonably good" bounds | smallest l forcing k-AP (=max+1) | none | the site calls this "order of magnitude", a paraphrase | Open |
| Er81 p.4 | asymptotic formula for r_3 and more generally r_k | smallest l (=max+1) | 10 000 dollars | "such an asymptotic formula": unclear whether k=3 alone qualifies | Open |
| Er97c p.51 | "any asymptotic formula for r_k(n)" | (context) | $1000 | "any": unclear whether one k suffices | Open |
| Va99 1.27 | order of magnitude | max size in {1..n} | none | posthumous; compiled by others | Open |
| site /142 | "Prove an asymptotic formula for r_k(N)" | max size | $10000 (max on record) | merges Er81 and Er97c | Open |
| formal-conjectures 142.lean | `r k N ~ answer k` (answer := sorry) | `Set.IsAPOfLengthFree.maxCard` | — | trivially satisfiable with answer := r k (a vacuity hazard; see the weird-angles section) | Match (statement-level only) |

### Inferences
- The $10000 headline rests on one paper, Er81, submitted 1979. Erdős's last word on it (Er97c) is $1000 plus 'probably unattackable'. [PROVEN as a documentary inference]
- The site writes that in [Er80] *he* remarks we do not know whether r_k/r_{k+1} → 0 for any k ≥ 3. Er80 attributes that remark to **Szemerédi**, and says only that it is unproved even for k = 3. Attribution is lost and the scope slightly widened. [PROVEN, documentary]
- The site's "Erdős asked (much more reasonably) for the order of magnitude" fits Va99 1.27 and Er57 literally. It is an interpretation of Er80, whose wording is "reasonably good upper and lower bounds". [PROVEN, documentary]
- The definitional off-by-one (Er80 and Er81 count the smallest l forcing a k-AP) does not affect any asymptotic formula, since r_k → ∞. It would matter for exact formulas or small cases. [HEURISTIC]

### Gaps
- I did not see the original Combinatorica print pages, only the re-typeset archive file. That the journal also prints "10 000" is [UNVERIFIED]; the site independently reports $10000, which agrees.
- Er97c page numbers in the 2013 2nd edition were not checked.
- The full conference name and place for Er80 is truncated in the archive listing.
- Va99's compilers or editors are not named on the pages I saw.
- I did not check whether the journal or the archive file of Er81 differs elsewhere, for example in "In 1972 Szemerédi proved it".

---

## Q2. How #142 is presented and maintained today; the forum; Zach Hunter; the 27 Nov 2026 and earlier edits

### Takeaway
The live page (last edited 27 Nov 2026) shows $10000, the four sources, and short commentary. Since 6 Oct 2026 it no longer shows whether the problem is open. Only the external database still says **open**. Problem comments and proof claims are frozen. The thread holds one comment, by jleng01, asking whether one should expect an asymptotic formula at all. The page history shows six states between 2025 and 2026:
- 4 Apr 2026: the Er80 r_k/r_{k+1} remark was added.
- 27 Nov 2026, two edits 15 seconds apart: the explicit sentence naming Kelley–Meka, Green–Tao and Leng–Sah–Sawhney as the best known upper bounds was replaced by a pointer to #3, and "he asks" became "Erdős asked".
- #139 got the same consolidation 41 seconds later.

What Zach Hunter contributed is not documented anywhere I could find.

### Cited Findings

**Live page content (paraphrase; fetched 2026-11-29 PT).**
- The page shows: prize $10000; the problem statement; sources [Er80,p.92][Er81,p.4][Er97c][Va99,1.27]; tags *additive combinatorics* and *arithmetic progressions* (no *number theory* tag, unlike #3). [PROVEN, P] — [erdosproblems.com/142](https://www.erdosproblems.com/142)
- The commentary, in paraphrase:
  - Erdős called the problem 'probably unattackable at present'.
  - The $1000 of Er97c looks odd next to $5000 offered for, essentially, r_k(N) = o_k(N/log N) (#3).
  - Er81 offers $10000 and calls it 'probably enormously difficult'.
  - For the current upper bounds, see #3; an asymptotic formula is far out of reach even for k = 3.
  - In Er80 and Va99 Erdős asked, more reasonably, for the order of magnitude.
  - Er80 says it is unknown whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3.
  - See also #3 and #139. Additional thanks to: Zach Hunter.
  [PROVEN, P] — [erdosproblems.com/142](https://www.erdosproblems.com/142)
- Side panel: 0 proof expositions; Comments (1); Proof claims (0); Formalised statement: Yes (links `google-deepmind/formal-conjectures/.../142.lean`); OEIS A003002, A003003, A003004, A003005. Recommended citation: "T. F. Bloom, Erdős Problem #142, https://www.erdosproblems.com/142, accessed <date>". [PROVEN, P] — [erdosproblems.com/142](https://www.erdosproblems.com/142)
- The page links #3 and #139 but **not #140**, even though #140 is the k=3 log-power special case of the same circle of questions. [PROVEN, P]

**No status on the site; status lives in the external database.**
- Bloom's post *Changes* (6 Oct 2026) froze new problem comments and proof claims, stopped displaying problem statuses (every problem is shown in one neutral colour), and dropped credit or ownership language for future solutions. The static HTML confirms it: `<div class="problem-text" id=neutral>`. [PROVEN, P] — [blog: Changes](https://www.erdosproblems.com/forum/thread/blog:9)
- In `teorth/erdosproblems` (problems.yaml, fetched 2026-11-29), #142 has: prize "$10000"; status **open** (last_update 2025-08-31); formal_status *unformalized* (no Lean proof); formalized *yes* (statement exists, 2025-08-31); forum posts 1; OEIS A003002–A003005. [PROVEN, P] — [problems.yaml](https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml)
- Site facts from the same post: launched 28 May 2023 with just over 200 problems; comments added August 2025; by Oct 2026, 1221 problems, more than 9000 comments, nearly 2000 registered users, and 10k–25k unique visitors a day. [PROVEN, P] — [blog: Changes](https://www.erdosproblems.com/forum/thread/blog:9)

**Forum.**
- The only comment is by **jleng01**, at 20:35 on 09 Aug 2026 (post 8408), with one thumbs-up. It asks whether there is good reason to expect an asymptotic formula at all, as opposed to one that holds only along a subsequence of N. The thread now says posting is suspended. [PROVEN, P] — [forum/discuss/142](https://www.erdosproblems.com/forum/discuss/142)
- jleng01 is presumably a named researcher (inference unverified; inferred name redacted 2026-11-30). [UNVERIFIED]
- Proof-claims thread: none submitted. [PROVEN, P] — [proof claims](https://www.erdosproblems.com/forum/thread/142/proof-claims)
- Reaction counts:
  - Likes 11.
  - Open to collaboration 4.
  - Currently working on 11.
  - **Looks difficult 9**: TerenceTao, msawhney, TFBloom, jleng01, fefemath, RaziqStark, satsun93, Terrez1000, Rafikzeraoulia2025.
  - Looks tractable 4.
  - Could be formalisable 2.
  - Working on formalising 2: ATheo1 and umpolungfish, although a formal statement already exists.
  RaziqStark and satsun93 appear under **both** "Looks difficult" and "Looks tractable". [PROVEN, P] — [erdosproblems.com/142](https://www.erdosproblems.com/142)

**Revision history, reconstructed** ([history/142](https://www.erdosproblems.com/history/142)).
- *How to read the timestamps.* The history page shows old versions under timestamps, with diffs against the current text (`<ins>` = old-only, `<del>` = current-only). The site's own cached `/prizes/10000` listing (rendered "accessed 2026-10-16", showing "last edited 04 April 2026") contains exactly the text listed under the heading **2026-11-27 15:46:41**. So each heading is the time that version was **superseded**, not the time it was created. #3's history behaves the same way. [PROVEN, P for the data; the semantics are an inference, HEURISTIC with strong support] — [prizes/10000](https://www.erdosproblems.com/prizes/10000), [history/3](https://www.erdosproblems.com/history/3)
- **V0** (superseded at 2025-10-20 00:00:00). This was the oldest archived text. It had:
  - the 'unattackable' remark, the $1000/$5000 "seems odd" remark (without "(see [3])"), and the $10000 'enormously difficult' remark;
  - a sentence citing Kelley–Meka [KeMe23] (k=3), Green–Tao [GrTa17] (k=4) and Leng–Sah–Sawhney [LSS24] (k≥5) as the best known upper bounds;
  - "asymptotic formula far out of reach even for k=3"; "See also [3] and [139]";
  - literal `{P}` paragraph markers.
  There was **no** Er80/Va99 order-of-magnitude paragraph. [PROVEN, P]
- **V1** (2025-10-20 00:00:00 → 2026-04-04 15:52:47) added "(see [3])" and the Er80/Va99 order-of-magnitude sentence, then worded "he asks". It still lacked the r_k/r_{k+1} remark. [PROVEN, P]
- **V2** (15:52:47 → 15:53:42 on 2026-04-04) has a diff identical to V1's. What changed in this edit cannot be seen. [PROVEN, P]
- **V3** (2026-04-04 15:53:42 → 2026-11-27 15:46:41) added **the Er80 remark that r_k(n)/r_{k+1}(n) → 0 is not known for any k ≥ 3**. This is the version cached at `/prizes/10000`. [PROVEN, P]
- **V4** (15:46:41 → 15:46:56 on 2026-11-27) replaced the KeMe23/GrTa17/LSS24 sentence with a pointer to #3 for the current upper bounds. That edit also removed those three references from #142's bibliography. [PROVEN, P]
- **V5** (current, since 2026-11-27 15:46:56) changed "he asks" to "Erdős asked". [PROVEN, P]
- **Coordinated edits.**
  - #139, at **2026-11-27 15:47:27**, replaced its own explicit bounds (Kelley–Meka plus slight improvements by Bloom–Sisask [BlSi23], Green–Tao, Leng–Sah–Sawhney) with a pointer to #3. [PROVEN, P] — [history/139](https://www.erdosproblems.com/history/139)
  - #3 was rewritten on **2026-10-16** at 07:29:10 and 07:29:42 to add the OpenAI formalisation and PDF note, plus the Gowers / Leng–Sah–Sawhney bound sentences. [PROVEN, P] — [history/3](https://www.erdosproblems.com/history/3)
  - #140's only archived change, at 2025-10-20 00:00:00, is the removal of `{P}` markers. [PROVEN, P] — [history/140](https://www.erdosproblems.com/history/140)
- **Stale mirror.** As of 2026-11-29, `/prizes/10000` still renders the April 2026 text of #142, with the KeMe23 sentence and "he asks". It is out of sync with the live page. [PROVEN, P] — [prizes/10000](https://www.erdosproblems.com/prizes/10000)

**Zach Hunter.**
- The page thanks "Zach Hunter" without saying for what. Neither the history diffs (which track only the commentary text) nor the forum show his input. [PROVEN, P]; the contribution itself is [UNVERIFIED]
- Hunter, a PhD student at ETH Zürich, is relevant to r_k:
  - He co-authored *Improving Behrend's construction* with Elsholtz, Proske and Sauermann (arXiv:2406.12290, 18 Jun 2024). It is the first improvement on Behrend (1946) beyond lower-order factors: **r_3(N) ≥ N·2^{−(C+o(1))√(log₂N)}, C = 2√(log₂(24/7)) < 2√2**. [PROVEN, P] — [arXiv:2406.12290](https://arxiv.org/abs/2406.12290)
  - He wrote *New lower bounds for r_3(N)* (arXiv:2401.16106, later merged into the paper above). [P] — [arXiv:2401.16106](https://arxiv.org/abs/2401.16106)
  - He works on van der Waerden numbers: Combinatorica 42 (2022); Israel J. Math. 267 (2025); with Fox, *Three-color van der Waerden numbers grow super-exponentially*, arXiv:2606.02541 (1 Jun 2026). [P] — [homepage](https://zachhunter.xyz/), [arXiv:2606.02541](https://arxiv.org/html/2606.02541v1)

**Maintainer context, 2026.**
- Bloom's *Erdős problems in the OpenAI proofs* (8 Oct 2026) lists 25 problems with OpenAI claims (from a repository released Tue 6 Oct 2026). **#3 and #138 are on the list; #142 is not.** For #3:
  - the 198-page PDF claims |A| ≤ exp(−(log N)^{c_k})N for k-AP-free A ⊆ [N], all k ≥ 3;
  - the Comparator challenge file states only Erdős's #3;
  - the Lean code appears to prove only |A| ≤ exp(−(log log N)^{1+c_k})N.
  Bloom adds disclaimers: he has not checked the proofs, and there are plagiarism accusations. [PROVEN, P] — [blog: OpenAI proofs](https://www.erdosproblems.com/forum/thread/blog:10)
- Bloom's *Top 10 Erdős Problems* (16 Apr 2026) presents #3 and #139 together. It repeats the conventional attribution of #139 to ErTu36. It says the bound needed for #3, roughly r_k(N) ≤ N/(log N)^{1+o(1)}, is likely still far from the truth. [PROVEN, P] — [blog: Top 10](https://www.erdosproblems.com/forum/thread/blog:5)

### Inferences
- The 27 Nov 2026 consolidation (#142 at 15:46, #139 at 15:47) moved the "current bounds" record onto #3. The most plausible reason is that the Sept/Oct 2026 OpenAI claim made "best known bounds for k ≥ 4" contested. [HEURISTIC]
- The r_k/r_{k+1} remark entered the page on 4 Apr 2026, not 27 Nov 2026. [PROVEN, given the timestamp semantics above]
- "2025-10-20 00:00:00" is most likely a migration artefact: an exact midnight, with `{P}` markers converted on #3, #139, #140 and #142. Content changes between V0 and V1 may have happened at unknown earlier times. [HEURISTIC]
- After Oct 2026, if #142 were solved, the site would record the result without credit-giving language and without a status colour. [PROVEN as policy; the implication is HEURISTIC]

### Gaps
- When the #142 page was first created (before 2025-10-20; the site launched May 2023) is unknown.
- The invisible V1→V2 change of 4 Apr 2026 is unknown.
- The provenance and date of the "Additional thanks" field, and Hunter's contribution, are unknown. It may have arrived by DM or email, which is not public.
- The Prizes and tag listing pages appear to be cached or stale; how often they refresh is unknown.

---

## Q3. The prize inconsistency, and prizes for every r_k-related problem

### Takeaway
For #142 Erdős stated **$10,000** in 1979/81 and **$1000** in 1996/97. The site shows $10000 because its policy is to display the highest amount Erdős is on record as offering. The "oddness" the site notes, a $1000 asymptotic-formula prize versus $5000 for #3, is **internal to Er97c**: $1000 on p.51, $5000 on p.52. In Er81 the ordering was coherent: $10,000 for the formula against $3000 for #3. Payment now runs through the Combinatorics Foundation (Steve Butler) and requires journal publication plus documentation of the offer.

### Cited Findings

| Problem | Source (verified by me) | Year | Offer |
|---|---|---|---|
| #142 asymptotic formula | Er80 p.92 | 1980 | **none** (wish only) |
| #142 | Er81 p.4 | 1981 (rec. 1979) | **10 000 dollars**, 'probably enormously difficult' |
| #142 | Er97c p.51 | 1997 (written ≤1996) | **$1000** "for any asymptotic formula for r_k(n)", then 'probably unattackable at present' |
| #142 | Va99 1.27 | 1999 | none (order of magnitude) |
| #3 reciprocal sum | Er80 p.92; Er81 p.4 | 1980; 1981 | **3000 dollars** |
| #3 | Er97c p.52 | 1997 | **$5000** |
| #139 r_k(n)=o(n) | Er80 p.91; Er81 p.4; Er97c p.51 | 1980–97 | **1000 dollars** (past tense: "offered"; Er97c: in the early '70s) |
| #140 r_3 ≪ N/(log N)^C ∀C | Er97c p.51 | 1997 | **$500** |
| #138 vdW, W(k)^{1/k}→∞ | Er80 §1 | 1980 | **500 dollars** |
| #4 (parallel case) | Er97c (scan excerpt) | 1997 | revalued **$10,000 → $5000**, with $10,000 reserved for a stronger bound |

Sources: [Er80](https://www.renyi.hu/~p_erdos/1980-03.pdf), [Er81](https://www.renyi.hu/~p_erdos/1981-16.pdf), [Er97c](https://link.springer.com/chapter/10.1007/978-3-642-60408-9_3), [Va99](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf). [PROVEN, P]

- **Site policy (FAQ).** Erdős was not always consistent about prize values; where values conflict, the site shows the highest amount he is on record as offering. The site will not pay. Prizes are now awarded by the **Combinatorics Foundation**, administered by **Steve Butler**, only after publication in a reputable journal with documentation that Erdős offered the amount. The site owner has no influence over awards. [PROVEN, P] — [FAQ](https://www.erdosproblems.com/faq)
- **Prizes page.** $10000: 2 problems (#4 and #142). $5000: 1 (#3). $1000: 10. $500: 32. $0: 1107. Total value 59,733 dollars. [PROVEN, P] — [prizes](https://www.erdosproblems.com/prizes), [prizes/10000](https://www.erdosproblems.com/prizes/10000)
- **Site amounts for the r_k cluster:** #3 $5000, #139 $1000, #140 $500, #142 $10000, #138 $500. [PROVEN, P] — [3](https://www.erdosproblems.com/3), [139](https://www.erdosproblems.com/139), [140](https://www.erdosproblems.com/140), [138](https://www.erdosproblems.com/138)
- **Third-party ledger.** The *Prize Problem Ledger* lists #142 as PPL 123: $10000, "Paul Erdős / Combinatorics Foundation", "Open since 1980", last checked 2026-07-26. [PROVEN that it says this; tier W] — [prizeproblems.org/problems/123](https://prizeproblems.org/problems/123/)

### Inferences
- Under a "latest offer prevails" rule, #142 would be worth $1000 and the site total would fall by $9000. [HEURISTIC]
- In Er97c, unlike #4, Erdős gives no explicit revaluation language for #142. Whether $1000 was deliberate, a slip, or a token value for a problem he thought hopeless is undetermined. [SPECULATION]
- Er81's 10,000 dollars is for "such an asymptotic formula", following "for r_3(n) and more generally for r_k(n)", and Er97c says "any asymptotic formula". Whether a formula for k = 3 alone would qualify is a genuine ambiguity in the prize claim. [HEURISTIC]
- Logically, an asymptotic formula of any plausible shape (anything well below N/(log N)^{1+δ}) would settle #3. So, as the site notes, the higher-valued #3 is weaker than #142. [HEURISTIC]

### Gaps
- Whether the Combinatorics Foundation has a written rule for conflicting offers (highest, latest, or the documented offer of the claimant's choice).
- Whether #139's $1000 (Szemerédi) and #140's $500 (Kelley–Meka 2023) were ever paid.
- Whether AI-produced proofs are eligible, and who the payee would be.
- Whether any other source gives yet another amount for #142. I checked only the four cited sources plus Er57 and Er61 (neither has a #142 prize).

---

## Q4. Origins: Erdős–Turán 1936, Szekeres, Salem–Spencer 1942, Behrend 1946, and a timeline of every formula conjectured for r_k(N)

### Takeaway
ET36 defines r(N) for 3-AP-free sets. It proves r(2N) ≤ N (N ≥ 8) and r(N) < (4/9+ε)N, then (3/8+ε)N. It says r(N) = o(N) is probable. It reports **Szekeres's** exact conjectures: r((3^k+1)/2) = 2^k, and for every prime p, r_p(((p−2)p^k+1)/(p−1)) = (p−1)^k. Both would make r_k grow like a fixed power N^{log(k−1)/log k}. ET36 also contains a **computational error**: r(20) = 8, where the true value is 9. Salem–Spencer (1942) explicitly refuted the widely held power-law conjecture. Behrend (1946) sharpened the refutation.

Retrospective drift followed. From 1961 on, Erdős described the power law as Erdős–Turán's own conjecture. Szekeres's exact conjectures still hold in **every case ever computed**, yet are false asymptotically.

### Cited Findings

**ET36 — Erdős & Turán, *On some sequences of integers*, J. London Math. Soc. 11 (1936), 261–264** (received 6 June 1936, read 18 June 1936; Manchester / Budapest). [PROVEN, P] — [ET36 scan](https://www.renyi.hu/~p_erdos/1936-05.pdf)
- They call a set in [1,N] with no three terms in arithmetic progression an "A sequence", and r(N) the maximum size. [PROVEN, P]
- Theorem I: r(2N) ≤ N for N ≥ 8. It holds for N = 4, 5, 6 but fails for N = 7, since r(14) = 8. The proof uses translation and reflection invariance, giving subadditivity r(m+n) ≤ r(m)+r(n). [PROVEN, P]
- The values they state: r(8)=4, r(9)=5, r(10)=5, r(11)=6, r(12)=6, r(13)=7, r(14)=8, r(17)=8, r(18)=r(19)=r(20)=8, r(21)=9, r(22)=r(23)=9, r(41)=16. [PROVEN, P]
- Theorem II: r(N) < (4/9+ε)N for large N, from r(17) = 8. Then r(N) < (3/8+ε)N, which they call the best result at present. They add that r(N) = o(N) is probable. [PROVEN, P]
- **Szekeres's conjectures, as reported.** First, r((3^k+1)/2) = 2^k, said to be proved for k = 1–4. A footnote gives the lower bound: integers ≤ (3^k−1)/2 with no ternary digit 2, shifted by +1. Second, for any k and any prime p, r_p(((p−2)p^k+1)/(p−1)) = (p−1)^k, where r_l is the maximum size of a subset of [1,N] with no l terms in AP. [PROVEN, P]
- **Consequences they draw from Szekeres's conjectures.** First, for every k there would be infinitely many k-term APs of primes. Second, a new proof of van der Waerden's theorem with much better limits: if f(k,l) is the least N such that any l-colouring of [1,N] has a monochromatic k-AP, then **f(k,l) < k^{ck log l}**. [PROVEN, P]

**The r(20) error ("bug" in the first paper).**
- Er57 Problem 10 says ET36's claim of the k=4 case, r_3(41) = 16, was deduced from r(20) = 8, which they had claimed to prove by trial and error. A. Makowski showed r_3(20) = 9 and r_3(18) = r_3(19) = 8 (private communication). [PROVEN, P] — [Er57](https://www.renyi.hu/~p_erdos/1957-13.pdf)
- OEIS A003002 confirms a(17)=a(18)=a(19)=8, **a(20)=9**, a(21)=a(22)=a(23)=9, **a(41)=16**, **a(122)=32**. The b-file covers n = 0..211 (F. A. C. Cariboni). [PROVEN, P] — [A003002](https://oeis.org/A003002), [b-file](https://oeis.org/A003002/b003002.txt)
- Dybizbański (EJC 2012) credits Sharma (EJC 2012) with showing that Erdős and Turán gave the wrong value of r(20). Dybizbański's computation r(122) = 32 confirms Szekeres's conjecture for k = 5. [PROVEN, S] — [Dybizbański 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p15/pdf)
- My reconstruction of the damage [HEURISTIC]:
  - The doubling lemma behind ET36 is r(2m+1) ≤ 2r(m). From r(20) = 8 it gives r(41) ≤ 16. With the true r(20) = 9 it gives only r(41) ≤ 18, so their proof of r(41) = 16 fails. The value itself is true, so the k=4 case was right for a wrong reason.
  - The 3/8 bound survives. It follows from the correct r(23) = 9: 9/24 = 3/8. The 4/9 bound follows from the correct r(17) = 8: 8/18 = 4/9.

**Szekeres's exact conjectures against all computed data.**
- p = 3: true for k ≤ 5 (r(2)=2, r(5)=4, r(14)=8, r(41)=16, r(122)=32). The k = 6 case, r_3(365) = 64, is **undetermined**, since the OEIS data stop at n = 211. [PROVEN, P] — [A003002 b-file](https://oeis.org/A003002/b003002.txt)
- p = 5: r_5(4) = 4, r_5(19) = 16, r_5(94) = 64, matching (p−1)^k for k = 1, 2, 3. The b-file covers n ≤ 115. [PROVEN, P] — [A003004 b-file](https://oeis.org/A003004/b003004.txt)
- Asymptotically, both conjectures are **false**. Salem–Spencer give r_3(N) ≥ N^{1−o(1)}, and trivially r_p(N) ≥ r_3(N), since a 3-AP-free set has no longer APs. So the growth N^{log(p−1)/log p} is impossible. [PROVEN]

**Salem & Spencer 1942, PNAS 28, 561–563** (Harvard/MIT and Stanford; communicated 26 Oct 1942; doi 10.1073/pnas.28.12.561).
- They say it has been widely conjectured that ν(N) = O(N^α) for some α < 1, and more precisely α = log 2/log 3. This corresponds to integers whose ternary digits are 0 and 2 only, footnoted to ET36. Their aim is to prove that ν(N) = O(N^α) is false for **every** α < 1. [PROVEN, P] — [JSTOR scan via UMD](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/3ap-salem.pdf), [PMC1078539](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078539)
- They also build an infinite progression-free sequence with more than N^{1−a/log log N} terms up to N. They extend the method to perfect sets in (0,1) with the midpoint-free property and Hausdorff dimension above every α < 1. [PROVEN, P] — same
- Behrend's summary of their bound: ν(N) > N^{1−(log 2+ε)/log log N}. [PROVEN, P] — [PNAS Behrend 1946](https://www.pnas.org/doi/10.1073/pnas.32.12.331)

**Behrend 1946, PNAS 32, 331–332** (Melbourne; communicated 18 Oct 1946; doi 10.1073/pnas.32.12.331; PMC1078964; PMID 16578230).
- He shows **ν(N) > N^{1−(2√(2 log 2)+ε)/√(log N)}** for non-negative integers < N, using digit vectors of fixed Euclidean norm (spheres contain no three collinear points). [PROVEN, P] — [PNAS](https://www.pnas.org/doi/10.1073/pnas.32.12.331), [PMC1078964](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964)

**Retrospective accounts (Erdős) and the attribution question.**
- **Er57** (#10): ET36 conjectured lim r_3(n)/n = 0 and reported Szekeres's conjecture. The problem itself seems much older: Schur probably gave it to Hildegard Ille **in the 1920's**. The motivation was that r_k(n) < n/2 would imply van der Waerden. Er57 also cites Behrend (1938) for: lim r_k(n)/n = c_k exists, and either every c_k = 0 or c_k → 1. Salem–Spencer [1942, and a 1952 Nieuw Arch. paper] and Behrend [1946] refuted Szekeres. [PROVEN, P; Behrend 1938 and Salem–Spencer 1952 themselves are UNVERIFIED by me] — [Er57](https://www.renyi.hu/~p_erdos/1957-13.pdf)
- **Er61** (#19): the first publication on r_k(n), by Turán and Erdős, is where the conjecture **r_k(n) < n^{1−ε_k}** was put forward. Schur gave the problem to Hildegard Ille **around 1930**. Salem–Spencer disproved the power law. Moser (1953) built an infinite sequence meeting Behrend's bound. For k > 3, the plausible conjecture r_k(n) = o(n) is still open. [PROVEN, P] — [Er61](https://www.renyi.hu/~p_erdos/1961-22.pdf)
- **Er80** p.91 and **Er97c** p.51 both say that they first believed the power law. [PROVEN, P]
- **Green 2026** (*Arithmetic progressions at the Journal of the LMS*, J. London Math. Soc. 113, ORA date 2026-03-15) makes three points:
  - The conventional legacy of ET36, that it defined r_k and conjectured r_k(N) = o(N), is not unproblematic, because that conjecture is not actually written down in ET36.
  - With help from erdosproblems.com/139, the 1961 problems paper seems to be its first appearance in print, where it is called plausible.
  - Szekeres's two conjectures turned out badly wrong; for an extensive (occasionally speculative) discussion he points to Soifer, *The New Mathematical Coloring Book*, 2nd ed., 2024, ch. 38.
  [PROVEN, S/P] — [Green 2026 PDF](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j), [ORA record](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4)
- Conventional secondary accounts say Erdős and Turán conjectured r(n) < n^{1−c}. This follows Erdős's later recollections, not the 1936 text, which attributes the power law to Szekeres. [PROVEN, S] — [MathWorld](http://mathworld.wolfram.com/NonaveragingSequence.html), [Dybizbański 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p15/pdf), [Bloom Top 10](https://www.erdosproblems.com/forum/thread/blog:5)

**Timeline of every formula or growth form conjectured, claimed or asked for r_k(N), and what happened to it.**

| # | Year / where | Formula or growth form | Type | Fate (as of 2026-11-29) |
|---|---|---|---|---|
| 1 | 1936, Szekeres (in ET36) | r_3((3^k+1)/2) = 2^k, so r_3 ≍ N^{log 2/log 3} ≈ N^{0.631} | exact conjecture | true for k ≤ 5 (OEIS); asymptotically false (SS42); smallest failing k **unknown** [P: ET36, OEIS] |
| 2 | 1936, Szekeres (in ET36) | r_p(((p−2)p^k+1)/(p−1)) = (p−1)^k, p prime, so r_p ≍ N^{log(p−1)/log p} | exact conjecture | p=5 true for k ≤ 3 (OEIS); asymptotically false (r_p ≥ r_3 ≥ N^{1−o(1)}) |
| 3 | ≤1942, widely conjectured per SS42; recalled as Erdős–Turán's own (Er61/80/97c) | ν(N) = O(N^α), α < 1, i.e. r_k(n) < n^{1−ε_k} | growth conjecture | refuted by SS42: ν(N) > N^{1−(log 2+ε)/log log N} |
| 4 | 1936, ET36 | r(N) < (3/8+ε)N (proved); r(N) = o(N) "probable" | bound + conjecture | o(N) proved by Roth 1953 (r_3 ≪ N/log log N) [S: Er57/Er61 citations] |
| 5 | 1938, Behrend | lim r_k(n)/n = c_k exists; either all c_k = 0 or c_k → 1 | theorem | superseded by Szemerédi; [UNVERIFIED, cited secondhand in Er57] |
| 6 | 1946, Behrend | r_3(N) > N^{1−(2√(2log2)+ε)/√log N} | lower bound | lower-order improvements (Elkin, UNVERIFIED here); exponent constant improved 2024 (EHPS: C = 2√(log₂(24/7)) in base 2) [P: arXiv:2406.12290] |
| 7 | 1952–61: Salem–Spencer (k-term), Moser 1953, Rankin 1960/61 | N/exp(O((log N)^{c_k})) lower bounds for k ≥ 4 | lower bounds | standing (shape) [Bloom Top 10; primary papers UNVERIFIED here] |
| 8 | 1957, Er57 | "true order of magnitude of r_3 and r_k unknown" | question | **open** for every k ≥ 3 (k=3: exp(−c(log N)^{1/9}) vs exp(−C√log N)) [arXiv:2406.12290 intro] |
| 9 | 1961, Er61 | r_k(n) = o(n) for k > 3, "plausible" | conjecture | Szemerédi 1969 (k=4), 1975 (all k) [P: Green refs] |
| 10 | 1961, Er61 | r_k(n) < (1−ε)n/log n would give k primes in AP | implication | primes in AP: Green–Tao 2008, by another route (#219) |
| 11 | 1974, Yudin (per Er80) | r_3(n) < cn/log n | claim, no proof | never substantiated as far as I found; first rigorous bound below N/log N is Bloom–Sisask 2020 (arXiv:2007.03528, per site #3) |
| 12 | 1979/81, Er81 | asymptotic formula for r_3, r_k (10 000 dollars) | problem (#142) | **open** |
| 13 | 1979/81, Er81; 1980, ErGr80 (per site #140) | r_k(n) = o(n/(log n)^t) for every k, t | question / conjecture | k=3: Kelley–Meka 2023 (≤ N·exp(−c(log N)^{1/12}), arXiv:2302.05537), Bloom–Sisask 1/9; k ≥ 4: **claimed** 2026 (OpenAI), not human-verified |
| 14 | 1980, Er80 (Szemerédi's remark) | r_k(n)/r_{k+1}(n) → 0? | question | open (see file 04) |
| 15 | 1997, Er97c | r_3(n) < n/(log n)^c ∀c ($500) | problem (#140) | proved, Kelley–Meka 2023 |
| 16 | #3 threshold (Bloom 2026 gloss) | r_k(N) ≤ N/(log N)^{1+o(1)}, roughly equivalent to #3 | equivalence gloss | k=3 known (BlSi20); k ≥ 4 claimed 2026 (#3 "open (Lean)") |
| 17 | implicit, no source found | "Behrend is sharp", r_3 = N·exp(−(2√(2log2)+o(1))√log N) | candidate formula | **no one found asserting it** [UNVERIFIED]; its constant was beaten by EHPS 2024 |
| 18 | 2026, OpenAI manuscript (dated 23 Sep 2026) | r_k(N) ≤ N·exp(−(log N)^{c_k}), all k ≥ 3 | claimed theorem | [UNVERIFIED]; the Lean code reportedly proves only exp(−(log log N)^{1+c_k}) (Bloom); DB: #3 "open (Lean)" [P: blog:10, problems.yaml] |

### Inferences
- Every exact formula ever proposed for r_k(N) (rows 1–2) agrees with every computed value, yet is provably false asymptotically. This is the canonical "law of small numbers" case in this area. It also warns that any asymptotic conjecture fitted to computed data will be unreliable. [HEURISTIC]
- The power-law belief is variously Szekeres's (ET36), widely held (SS42), or Erdős–Turán's (Erdős 1961–97). The "Erdős–Turán conjecture r_k(N) = o(N)" is attested in print for general k only from 1961. Ownership of both founding conjectures has drifted. [PROVEN, documentary]
- Green and Bloom, both 2026, disagree on whether ET36 conjectured the k-general o(N) statement. The 1936 text sides with Green. [PROVEN, documentary]

### Gaps
- Behrend 1938 (Časopis Pěst. Mat. Fys. 67), Salem–Spencer 1952 (Nieuw Arch. Wisk. (2) 23), Moser 1953 and Rankin 1960/61 were not read. They are known here only through Er57, Er61 and Bloom.
- When r_3(41) = 16 was first correctly established, and by whom, is unknown. Possibly Wagstaff 1972 or Sharma 2012 [UNVERIFIED].
- Whether Sharma (2012) knew that Erdős had already acknowledged the r(20) error in 1957 is unknown.
- The smallest k at which Szekeres's exact conjecture fails, for p=3 and for p=5, is unknown.
- Whether Szekeres ever published his conjecture himself is unknown.
- Whether anyone explicitly conjectured "Behrend is sharp" (row 17) is unknown.

---

## Q5. What Erdős said elsewhere about the order of magnitude: r_k/r_{k+1}, surprise at N^{1−ε}, o(N/(log N)^t), van der Waerden, primes

### Takeaway
- The r_k/r_{k+1} → 0 question is **Szemerédi's**, as reported in Er80 p.92.
- Erdős said repeatedly that the Salem–Spencer bound N^{1−ε} overturned their first belief, and that only then did he see the real difficulty.
- He posed r_k(n) = o(n/(log n)^t) as a question in Er81, and priced the k=3 case at $500 in Er97c.
- From 1936 to 1997 he tied r_k to van der Waerden numbers, as the original motivation, and to primes in AP, as the main application.

### Cited Findings
- **r_k/r_{k+1}.** Szemerédi remarks that one cannot even prove r_k(n)/r_{k+1}(n) → 0; Erdős adds that as far as he knows this is unproved even for k = 3 (Er80 p.92). [PROVEN, P] — [Er80](https://www.renyi.hu/~p_erdos/1980-03.pdf)
- **Surprise.**
  - Salem–Spencer (1942) present their result as refuting a widely held conjecture. [PROVEN, P] — [SS42](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/3ap-salem.pdf)
  - Er80: Erdős realised the real difficulty of r_k = o(n) only after Salem–Spencer. [PROVEN, P] — [Er80](https://www.renyi.hu/~p_erdos/1980-03.pdf)
  - Er97c: at first they thought r_k(n) < n^{1−ε}. [PROVEN, P] — [Er97c](https://link.springer.com/chapter/10.1007/978-3-642-60408-9_3)
  - Er61: Salem–Spencer disproved the power-law conjecture. [PROVEN, P] — [Er61](https://www.renyi.hu/~p_erdos/1961-22.pdf)
- **o(N/(log N)^t).**
  - Er81 asks whether r_k(n) = o(n/(log n)^t) for every k and t. [PROVEN, P] — [Er81](https://www.renyi.hu/~p_erdos/1981-16.pdf)
  - Er97c: $500 for r_3(n) < n/(log n)^c for every c. [PROVEN, P]
  - Per site #140, ErGr80 and Er81 conjecture it for every k. [P site; ErGr80 text UNVERIFIED by me] — [140](https://www.erdosproblems.com/140)
  - Site #3 now says this is known for all k ≥ 3. That rests on the 2026 OpenAI claim (see Contradictions). [P] — [3](https://www.erdosproblems.com/3)
- **van der Waerden.**
  - ET36: Szekeres's conjecture would give f(k,l) < k^{ck log l}. [PROVEN, P]
  - Er57 and Er61: r_k(n) < n/2 would give van der Waerden, and this observation led Erdős and Turán to estimate r_k at all. [PROVEN, P]
  - Er80: they made the o(n) conjecture in view of the difficulty of bounding f(n). [PROVEN, P]
  - Er97c: they hoped for better estimates for W(k) this way. [PROVEN, P]
- **Primes in AP.**
  - ET36: Szekeres's conjecture would give infinitely many k-term prime APs. [PROVEN, P]
  - Er61: r_k(n) < (1−ε)n/log n would give k primes in AP. [PROVEN, P]
  - Er80 and Er81: #3 would imply long prime APs, and Er81 adds that r_k = o(n/(log n)^t) would too. [PROVEN, P]
  - Er97c: k *consecutive* primes in AP are unattackable even for k = 3. [PROVEN, P]
  - Per site #3, Er83c called #3 the "only way to approach" prime APs; the site comments on this as curious given Green–Tao. [P site; Er83c text UNVERIFIED] — [3](https://www.erdosproblems.com/3)
- **Schur–Ille origin.** The dating differs: 1920s (Er57), about 1930 (Er61), 1930s (Er80, told by Rothe in 1944). [PROVEN, P]

### Inferences
- Erdős's statements on the order of magnitude were mostly questions and prizes, not firm predictions. His only firm early prediction, the power law, was refuted within six years. [HEURISTIC]
- The van der Waerden motivation (r_k(n) < n/2 ⇒ vdW) explains why Erdős valued the qualitative o(n) result over formulas in the 1930s–60s. [HEURISTIC]

### Gaps
- Er81 and Er97c were not searched in full for further r_k remarks beyond the pages read. Er73, Er75b, Er76g, Er77c, ErGr79, Er82e and Er83c (other sources on #3 and #139) were not read.
- No source I read states Erdős's own guess for the true order of magnitude after 1946.

---

## Q6. erdosproblems.com problems closely related to #142 (status from teorth DB, 2026-11-29)

### Takeaway
There are 29 problems tagged *arithmetic progressions*, plus #138 (van der Waerden). The core cluster is:
- #3 ($5000, open (Lean))
- #139 ($1000, proved (Lean))
- #140 ($500, proved (Lean))
- #142 ($10000, open)
- #169 (reciprocal sums vs log W(k))
- #201 (G_k vs R_k)
- #138 ($500, open (Lean))
- #1186 (monochromatic k-AP counts, "perhaps an asymptotic formula")

### Cited Findings
Statuses and prizes come from [problems.yaml](https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml). One-line statements are paraphrased from the [tag page](https://www.erdosproblems.com/tags/arithmetic%20progressions) and the individual pages. [PROVEN, P]

| # | DB status | Prize | One-line statement (paraphrase) |
|---|---|---|---|
| 3 | open (Lean) | $5000 | Σ1/n = ∞ over A ⇒ A has arbitrarily long APs? (Lean proof linked from openai/math; "not yet digested by a human reader") |
| 138 | open (Lean) | $500 | Improve bounds on van der Waerden W(k), e.g. W(k)^{1/k} → ∞ (openai/math formal claim W_r(k) ≥ k^{ck log r}; Fox–Hunter 2026 for 3 colours) |
| 139 | proved (Lean) | $1000 | r_k(N) = o(N) (Szemerédi) |
| 140 | proved (Lean) | $500 | r_3(N) ≪ N/(log N)^C ∀C (Kelley–Meka) |
| 141 | open | — | k consecutive primes in AP? |
| 142 | open | $10000 | asymptotic formula for r_k(N) |
| 160 | open | — | h(N): colourings of [N] where every 4-AP has ≥ 3 colours |
| 169 | open | — | f(k) = sup Σ1/n over k-AP-free sets; f(k)/log W(k) → ∞? (source Er80 p.92) |
| 176 | open | — | N(k,ℓ): AP discrepancy of ±1 colourings |
| 177 | open | — | h(d): AP discrepancy with difference d |
| 179 | proved | — | F_k(N,ℓ): many k-APs force an ℓ-AP |
| 187 | open | — | 2-colouring: monochromatic AP with difference d of length f(d), infinitely often |
| 190 | solved (Lean) | — | H(k): monochromatic k-AP or rainbow AP |
| 192 | solved (Lean) | — | unit-vector-step sequences in ℝ^d and 3-APs |
| 194 | disproved (Lean) | — | every ordering of ℝ has a monotone k-AP? |
| 195 | open | — | largest k with a monotone k-AP in every permutation of ℤ |
| 196 | disproved (Lean) | — | every permutation of ℕ has a monotone 4-AP? |
| 197 | open | — | partition ℕ into two sets, each permutable to avoid monotone 3-APs? |
| 198 | disproved (Lean) | — | Sidon set ⇒ complement has an infinite AP? |
| 199 | disproved (Lean) | — | 3-AP-free A ⊂ ℝ ⇒ ℝ∖A has an infinite AP? |
| 200 | open | — | longest prime AP in [1,N] is o(log N)? |
| 201 | open | — | G_k(N) vs R_k(N); R_3/G_3 → 1? (Komlós–Sulyok–Szemerédi: R_k ≪_k G_k) |
| 219 | proved (Lean) | — | arbitrarily long APs of primes (Green–Tao) |
| 271 | open | — | greedy 3-AP-free sequences starting {0,n}: explicit description? |
| 272 | open | — | max number of subsets of [N] with pairwise intersections non-empty APs |
| 645 | proved (Lean) | — | 2-colouring ⇒ monochromatic 3-AP with d > x (Er80 p.93) |
| 984 | proved | — | 2-colouring with monochromatic APs from a shorter than a^ε |
| 1185 | solved (Lean) | — | Mauldin–Erdős: dense A and m-element B ⇒ 3-AP with difference from B−B |
| 1186 | open | — | δ_k: min density of monochromatic k-APs in 2-colourings; "perhaps an asymptotic formula" (Er80 p.93) |
| 1187 | solved (Lean) | — | monochromatic prime APs / prime-difference APs in finite colourings |

- #1186's page says Erdős thought an asymptotic formula for δ_k might be possible, while the site judges that unlikely. This is a sister case of the "asymptotic formula" genre. [PROVEN, P] — [1186](https://www.erdosproblems.com/1186)
- #201 shows that G_3(14) ≤ 7 < R_3(14) = 8, with R_k ≪_k G_k (KSS75). [PROVEN, P] — [201](https://www.erdosproblems.com/201)

### Inferences
- #142 sits at the top of a ladder of increasingly fine questions, each of which implies the ones below it:
  - asymptotic formula (#142)
  - order of magnitude (Er57/Er80/Va99)
  - log-power savings (#140 and its k-general form)
  - reciprocal sums (#3)
  - density zero (#139)

  Only the bottom rung is fully settled for all k by human-verified proofs; #140 is settled for k = 3. [HEURISTIC]

### Gaps
- Problems that touch r_k without the AP tag (e.g. under *ramsey theory*) were not listed exhaustively, apart from #138.

---

## Gaps, holes and blindspots

- **gap**: Zach Hunter's contribution to #142 is undocumented. No forum post or history diff identifies it.
- **gap**: The creation date of the #142 page, and its text before 2025-10-20, are unknown. V0 may itself be a migrated snapshot.
- **gap**: The content of the 2026-04-04 15:52:47 → 15:53:42 change is invisible in the diff.
- **gap**: The original Combinatorica print of Er81 was not seen; "10 000" was verified only in the Rényi re-typeset file (consistent with the site).
- **gap**: Er97c 2nd-edition pages, the full text around p.50, and the 1999 booklet's compilers were not checked.
- **gap**: Behrend 1938, Salem–Spencer 1952, Moser 1953 and Rankin 1960/61 are known here only secondhand.
- **gap**: The smallest k where Szekeres's exact conjecture fails is unknown. r_3(365) is beyond the OEIS data (n ≤ 211); r_5(469) is beyond them too (n ≤ 115).
- **gap**: Who first correctly computed r_3(41) = 16, and whether Sharma 2012 rediscovered the r(20) error that Erdős had already reported in 1957.
- **gap**: Whether #139's $1000 and #140's $500 were ever paid, and the Combinatorics Foundation's rule for conflicting offers (highest vs latest) and for AI-generated proofs.
- **gap**: The identities of forum handles (jleng01, msawhney, fefemath, …) are inferred, not verified.
- **gap**: No source states Erdős's own guess for the true order of magnitude after 1946, or an explicit "Behrend is sharp" conjecture.
- **hole**: Plain PDF text extraction silently drops numerals in DVI-derived Rényi PDFs (Type 3 fonts). Any agent pipeline verifying prize amounts by text extraction can wrongly report "no prize stated" without noticing.
- **hole**: The site's `/prizes/10000` listing serves a stale April 2026 rendering of #142. Readers of listing pages see outdated bound attributions, and nothing flags it.
- **hole**: The formal-conjectures `erdos_142` statement (`answer := sorry`) can be satisfied by answer := r k. A "formal proof" of it would carry no information, and nothing in the statement prevents that.
- **hole**: The site links the OpenAI `ErdosReciprocal.lean` as a "formalised proof", but that file is the challenge statement, ending in `sorry`. The proof is in a separate solution module, which Bloom says proves a weaker bound than the PDF claims.
- **blindspot**: Since 6 Oct 2026 the site shows no statuses. A reader of the canonical page cannot tell that #142 is open, or that #3 is "formally proved but informally open", without opening the external database.
- **blindspot**: Problems related to r_k outside the AP tag were not systematically enumerated.
- **blindspot**: Soifer (2024, ch. 38) has an extensive discussion of priority (Schur, Erdős–Turán, Szekeres) that I did not read.
- **gap**: The site's "[Er97c]" carries no page number, while the other three keys do. The relevant passage is p.51 (1st ed.).
- **gap**: #142 does not cross-link #140, #169 or #201.

## Contradictions / disputed points

- **conflict (attribution)**: The site says Erdős remarked, in Er80, that r_k/r_{k+1} → 0 is unknown. Er80 attributes the remark to **Szemerédi**, and says only that it is unproved even for k = 3.
- **conflict (origin of the power law)**: ET36 attributes the exact power laws to **Szekeres**. SS42 says the power law was widely conjectured. Erdős (Er61, Er80, Er97c) recalls it as Erdős–Turán's own belief, and Er61 says the 1936 paper put forward r_k(n) < n^{1−ε_k}, which the 1936 text does not literally do.
- **conflict (origin of r_k = o(N))**: Green (2026) says the k-general conjecture is not written in ET36 and first appears in print in 1961. Bloom's blog (16 Apr 2026), MathWorld and Dybizbański (2012) give the conventional attribution to ET36. ET36 states only that r_3(N) = o(N) is probable.
- **conflict (dates)**: Schur gave Ille the problem in the 1920s (Er57), around 1930 (Er61), or at some point in the 1930s (Er80, told by Rothe in 1944).
- **conflict (dates)**: Szemerédi's theorem is dated 1972 (Er81), 1974 (Bollobás, in the same 1997 volume as Er97c, per the scan) and 1975 (Acta Arith. 27 publication).
- **error (in ET36)**: r(20) = 8 is stated, but the true value is 9 (Makowski via Er57; OEIS). The derivation of r(41) = 16 fails, though the value is true. The 3/8 bound survives via r(23) = 9 (my reconstruction).
- **conflict (prize)**: $10,000 (Er81) vs $1000 (Er97c). The site shows the maximum. Er97c's own $1000 vs $5000 on adjacent pages is the "odd" pairing the site notes, and the site's "elsewhere" is in fact the next page of the same paper.
- **conflict (#3 page)**: #3 says r_k(N) ≪ N/(log N)^C for every C is "now known for all k ≥ 3". The same page calls the OpenAI PDF a *claim*, and the DB keeps #3's informal status "open" ("not yet digested by a human reader"). Partial support: the Lean code reportedly proves exp(−(log log N)^{1+c_k}), which would suffice, but it is not human-verified.
- **issue (#138 page)**: The page says the best general lower bound is W(k) ≫ 2^k (Kozik–Shabanov), and in the same breath links an OpenAI formal proof of W_r(k) ≥ k^{ck log r} for all r ≥ 2. For r = 2 that would answer the $500 question W(k)^{1/k} → ∞. DB status: "open (Lean)".
- **issue (DB field naming)**: #142 is `formal_status: unformalized` but `formalized: yes`. The first refers to a proof, the second to a statement. #140 is "proved (Lean)" yet `formalized: no`.
- **issue (site vs mirror)**: The live #142 page and the `/prizes/10000` listing show different versions of #142 (Nov vs Apr 2026 text).
- **issue (normalisation)**: r_k is defined as max size in [1,N] (ET36, Er61, Va99, site), as smallest l forcing a k-AP, i.e. max+1 (Er80, Er81), over integers < n (Er57), and over non-negative integers < N (Behrend). These are asymptotically equivalent but formally different functions.
- **issue (reaction data)**: Two accounts marked #142 both "Looks difficult" and "Looks tractable".
- **issue ("Open since 1980")**: The Prize Problem Ledger dates #142 to 1980. Er81 was received in 1979, the order-of-magnitude question is in print in 1957, and estimating r goes back to 1936 (and to Schur, per Erdős's undocumented recollection).

## Weird, opposite and distorted angles in this scope

- **Inverted prize ladder.** The harder problem (#142, which implies #3) is priced at $1000 in Er97c, and the easier one (#3) at $5000, on adjacent pages of one paper. In 1981 the ladder ran the right way ($10,000 vs $3000). The highest-value r_k problem on the site is the one Erdős himself last valued lowest.
- **A conjecture true on every computed case and false.** Szekeres's exact formulas match OEIS for p=3 (k ≤ 5) and p=5 (k ≤ 3), yet Salem–Spencer killed them asymptotically in 1942. No one knows the first counterexample. That makes it a "provably false, never observed false" statement.
- **True conclusions from a false premise.** ET36 derived two consequences from Szekeres's (false) conjecture: infinitely many k-term prime APs, now true (Green–Tao), and f(k,l) < k^{ck log l}. In 2026, lower bounds of exactly that shape appeared. Fox–Hunter show w(k;r) ≥ r^{(1−o(1))k log k} when r is super-polylogarithmic in k, which equals k^{(1−o(1))k log r}. The OpenAI formal claim is W_r(k) ≥ k^{ck log r}. If the 1936 upper bound were also true, multicolour van der Waerden numbers would be pinned to k^{Θ(k log r)}. It is a possible "mirror image" of a consequence of a false conjecture. [SPECULATION; the upper bound is wide open, and the best known is Gowers's tower] — [arXiv:2606.02541](https://arxiv.org/html/2606.02541v1), [138](https://www.erdosproblems.com/138)
- **Right answer, wrong proof, in the first paper on the subject.** r(41) = 16 was derived from the false r(20) = 8, and the value turns out true. The error was found by Makowski (by 1957) and apparently found again by Sharma (2012), 55 years apart. It is a natural "corecursive deduplication" failure of the literature.
- **A phantom theorem.** Yudin (1974) stated without proof r_3(n) < cn/log n, a bound humans first rigorously beat 46 years later (Bloom–Sisask 2020).
- **Memory as a distorting lens.** Erdős's dating of the Schur–Ille episode drifts by a decade across three papers. His account of what the 1936 paper conjectured drifts from "Szekeres conjectured a power law" to "we enunciated r_k < n^{1−ε_k}".
- **The only public discussion of #142 questions whether #142 makes sense.** The single forum comment asks whether an asymptotic formula should exist at all, as opposed to one along a subsequence. Then the thread was frozen.
- **A $10000 problem that the canonical site no longer calls "open".** Statuses were hidden on 6 Oct 2026. Experts mark it "Looks difficult". Eleven accounts say they are "currently working on" it, and two say they are "working on formalising" a statement that is already formalised.
- **The formal statement is trivially provable.** `erdos_142` asks for `r k N ~ answer k` with `answer := sorry`, so `answer := r k` closes it. Formalisation cannot capture "explicit formula" (see file 08a/10). The variant named `lower` actually states an upper bound, r_k = o(N/log N), and that variant comes from the site's commentary about #3's prize, not from any #142 source. — [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean)
- **"Formal proof" links point to a `sorry`.** #3's "formalised proof" link opens a challenge file whose theorem is `sorry`. That is normal for Comparator challenges, but uncanny for readers. — [ErdosReciprocal.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.lean)
- **Unreadable numerals.** The primary record of the $10,000 offer is invisible to standard text extraction. To a naive AI pipeline, the prize "does not exist" in the source.
- **The citation "p.4"** is a page of a re-typeset digital copy, not of the journal. The site's citation is reproducible only against the Rényi file.
- **'Probably unattackable at present' may also cover the $500 problem** (r_3 < n/(log n)^c) that was attacked successfully in 2023 (Kelley–Meka). On that reading, Erdős's pessimism was half-falsified.
- **Erdős's "only way" claim** (Er83c, per site #3): #3 was supposedly the only route to prime APs. Green–Tao found another route, without #3.
- **Self-modifying documentary trail.** The commentary of #142 itself changed six times (2025–2026) partly in response to AI claims elsewhere (#3). The "history of #142" now includes the history of the page about #142.

## Leads not followed (and why)

- **ErGr80** (Erdős–Graham 1980, Monographies de L'Enseignement Mathématique), p.11, on the k-general log-power conjecture: no open scan located within budget.
- **Er83c** (the "only way to approach" remark) and Er73, Er74b, Er75b, Er76g, Er77c, ErGr79, Er82e, Er85c, Er90 (the other sources for #3 and #139): not read, for budget. They might hold further prize statements on r_k.
- **The rest of Er61** (pages 13–34) and the rest of Er81 (pages 5–22): not read, since the r_k passages were found early.
- **Sharma 2012** (EJC 19, #P27) and Wagstaff 1972 (Math. Comp. 26): not read. They matter for who corrected r(20) and confirmed r(41).
- **Soifer 2024 ch. 38**: not accessible within budget. Green flags it as extensive but occasionally speculative on priority.
- **OpenAI paper.pdf (198 pp.) and reasoning trace (family 159)**: out of scope; see files 14 and 10. I only verified the repo metadata: created 2026-10-06; README describes 730 manuscripts in 375 families, ~42% formalised; manuscript dated September 23, 2026; ErdosReciprocal.json names solution module `OAI.Combinatorics.Progressions.Main`. — [openai/math](https://github.com/openai/math)
- **K. C. Rubin 1973 scanned correspondence** (linked from OEIS A003002): not read; scope 05.
- **Erdős's correspondence** about the Er97c $1000 figure, and a possible typo: no source known.
- **Szekeres's own papers**, to see whether he published the conjecture: not searched, for budget.
- **The full #139 and #3 forum threads**: not read; #3 has 2 comments.
