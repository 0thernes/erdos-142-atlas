# Erdős #142 • Research and verification record

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)  
11 December 2026 · Working record for *Small maximal progression-free sets on intervals of every length*

## Decision

**Keep the main problem open.** [Problem 142](https://www.erdosproblems.com/142) asks for an asymptotic equivalent for the largest progression-free set. A small maximal set gives an upper bound on the minimum size of a maximal set. It cannot supply the required equivalent for the maximum. This release addresses target 20 and audits the surrounding program. No claim of priority, peer review, acceptance, registration, or official certification is made.

**Main contribution.** The earlier project scripts `saturation/verify_endpoint_lift.js` and `saturation/verify_three_halves.js` already use radix 45 and the second tests the common factor 3/2. Both passed another run. The paper organizes this construction into a transfer theorem for every interval length. Its 47 leading-block certificates and Lean proofs establish the integer inequalities and existence of the required sets for every positive length. This is a formalization and extension of the project work. No independent rediscovery or priority is claimed.

## Evidence and versions

The reference sources are the six distinct inputs below. The second upload names had identical listed byte lengths. No inference of byte-for-byte identical contents is required. The original six were used. The two PDFs were extracted through their final pages. This was a targeted mathematical audit, with independent checks listed below. It does not certify every theorem, script, historical claim, or external reference in the PDFs.

| Input | Scope and use |
| --- | --- |
| [Erdős #142 — The Joint Fixed Point.pdf](https://chatgpt.com/library?file_id=libfile_fde3_f-1ee5802af9508191829b06f73a93b046_12c8c89ca22c8191b43158ba77825c22&account_id=personal) | 112 pages, Atlas v0.24.3. Sections 9–11, claims, countermodels, appendices K, M, U and the original zone list. |
| [Erdős #142 — The Senior's Complete Lesson Plan, Field Guide & Verification Bible.pdf](https://chatgpt.com/library?file_id=libfile_fde3_f-599926598e8c81918a9cf5fa87f833c1_12c8c89ca22c8191b43158ba77825c22&account_id=personal) | 17 pages. Definitions, lesson examples, timeline, exercise keys and source taxonomy. |
| [erd_s_142_interactive_verification_lab_v0_24_3_synced.html](https://chatgpt.com/library?file_id=libfile_fde3_f-05bbe79aa354819181a6d22c21883f3e_12c8c89ca22c8191b43158ba77825c22&account_id=personal) | Interactive lab. Parsed all ten periodic presets and the beta table. Audited input parsing, countermodel and rounding routines. |
| [erd_s_142_v0_24_3_math_only_forensic_audit.md](https://chatgpt.com/library?file_id=libfile_fde3_f-c15085f0b1f081919eb7a48580ad2e66_12c8c89ca22c8191b43158ba77825c22&account_id=personal) | 46 lines. Checked the arithmetic allegations and separated stale records from actual contradictions. |
| [erd_s_142_28_frontier_attack_angles_4_day_sprint_roadmap.md](https://chatgpt.com/library?file_id=libfile_fde3_f-a7f521532cf0819180c4ce0acc597567_12c8c89ca22c8191b43158ba77825c22&account_id=personal) | 192 lines. Twenty-eight numbered objectives. Preserved all 28 below. |
| [Gemini Hydrogen Is GOAT.txt](https://chatgpt.com/library?file_id=libfile_fde3_f-107db1c69d8c819189de6146f06f651a_12c8c89ca22c8191b43158ba77825c22&account_id=personal) | 71 lines. Authorship and research goals. This is a brief and supplies no mathematical evidence. |

Earlier work included [ProgressionFrontier.tex](https://chatgpt.com/library?file_id=libfile_fde3_f-0e4180bdb48881919e80b46ab4ecf8a7_12c8c89ca22c8191b43158ba77825c22&account_id=personal), [RatioFrontier.mjs](https://chatgpt.com/library?file_id=libfile_fde3_f-cd12b3eda1fc8191914d47553b08b0f7_12c8c89ca22c8191b43158ba77825c22&account_id=personal), [Interval142.lean](https://chatgpt.com/library?file_id=libfile_fde3_f-a05e3cf3df3081918d1d68f6aeab3e76_12c8c89ca22c8191b43158ba77825c22&account_id=personal) and [Verify142.mjs](https://chatgpt.com/library?file_id=libfile_fde3_f-b9dbfb6146548191a7c698a97a23157d_12c8c89ca22c8191b43158ba77825c22&account_id=personal). The later working files supersede several numbers in the first drafts. No unexamined prior conversation is treated as a proof.

**Fixed reference.** [0thernes/erdos-142-atlas @ ab59e43c](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/CHANGELOG.md) is the comparison snapshot, distinct from the uploaded edition 5217a6aa. Links in this record refer to that snapshot unless marked otherwise. “Atlas reports” below attributes a result to its authors. It does not mean that every external build or certificate was replayed in this review.

**Additional records.** The [Frontier Dossier roadmap](https://github.com/0thernes/erdos-142-frontier-dossier/blob/440b12c23cb8aeb93ee07ea99c29fa315d6edfac/lab/roadmap_review/ROADMAP-08-28.md) and the project files for [item 20](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/saturation_powers) and [item 21](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/h5_five) give additional results outside the six inputs. Entries described as reported below are attributed to the respective project. The later dossier changes several status judgments that one would make from the uploaded edition alone.

## What was tested

| Test | Outcome and limit |
| --- | --- |
| New generators | All 20 radix-five and 1,980 radix-45 ordered start/step pairs passed. All 2 and 25 missing digits have signed endpoint completions. Removing any single selected digit prevents endpoint completion of that digit. This is inclusion minimality for the generator, not optimal cardinality among generators. |
| Leading blocks | 12 cases for k=4 and 176 for k=5. The printed 47 hexadecimal masks were independently decoded and checked by scanning ordinary progressions of both endpoint orientations. Integer powers settle the prefactor comparisons. |
| Boundary behavior | 37 sample lengths through 8,101. At 8,099, 8,100 and 8,101 the constructed five-term sets have sizes 1,280, 1,600 and 1,600. A size jump of this construction says nothing about a necessary jump of the minimum. |
| Earlier round-three calculation | Verify142 passed 39,212 distinct patterns. RatioFrontier passed four families with 1,063,243, 1,501,821, 2,046,094 and 2,707,477 sampled configurations. The largest checked 7,990,396 four-site distributions. Minimum lifted slack and atom were zero. The proof that the enumerated arrangement suffices is a mathematical step outside the script. |
| Finite exercises | Enumeration gave two size-ten optima in [24]. None extends any of the 25 size-six left halves. Sixteen best extensions reach eight, nine reach nine. |
| Lab presets and ratios | All ten embedded words passed every nonzero step below the respective period. Exact rational arithmetic reproduced all 17 entries from 26 to 42 against the [Atlas CSV](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/angle23/doubling.csv). Checking a feasible periodic word establishes a lower bound only. |
| Lean and typesetting | Lean 4.35.0 compiled the standalone file with warnings as errors in a fresh directory. Six conclusion reports use only propext, Classical.choice and Quot.sound. The integer comparisons have no axiom dependencies. No admitted proof, custom axiom or native decision shortcut appears in the file. Both JavaScript programs ran under Node.js 25.8.2. Tectonic compiled the paper, and the rendered pages were inspected. |

## Corrections with mathematical consequences

1. **Base-43 slot.** [Paper 4](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/papers/journal/paper4-ap-saturation/main.tex) calls the five-term witness a slot-two lift. Its [actual theorem](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lean/PrimeBaseSaturation.lean) instantiates s=0. A missing extreme digit cannot be the centre of a nonconstant progression within the digit interval. Use endpoint slot zero for this construction.
2. **Remainder bound.** The set {1,2,4,5} is triple-free, giving excess at least 3/2 at length five. With the printed 19-site upper certificate, the block expressions 3·9.1316292+4=31.3948876 and 4·9.1316292+4=40.5265168 both exceed half the total length. This invalidates that argument at 62 and 81. It does not disprove the target inequality. A separate covering or dual is required.
3. **Ceiling correction.** For the lab parameters the floors at 2 and 4 are 1 and 3. Their sum test fails. A ceiling preserves subadditivity of a subadditive real function. The phrase “strictly subadditive” in the lab is false since the ceiling satisfies U(1)+U(1)=U(2)=2. The interface hard-codes a success suffix even if the failure count changes. Report the count and distinguish a finite scan from a proof.
4. **Dimension rounding.** With d*=sqrt(2 ln N/ln 2), scaled loss is (ln 2)(d−d*)² sqrt(ln N)/d. At N=69 the nearest choice d=3 gives 0.11662815196. The other choice d=4 gives 0.09083034906. The optimal-integer bound cannot be labeled a nearest-integer bound. The uniform digit distribution has zero relative entropy against itself. A stationary point of that objective alone is no construction improvement.
5. **Scope and units.** Use 117 beyond the stated printed cutoff baseline, since 67+26+19+5=117. The cutoff at k=6,D=5 belongs to the baseline. Do not use the withdrawn S28 as evidence. Treat labeled cocycle records separately from group isomorphism classes. Do not use the varying historical Lean declaration counts as one release count. A base-two construction coefficient C becomes C√ln 2 in natural logarithms.
6. **Further editorial repairs.** The printed fraction 20,715,833/2,500,000 is 8.2863332. The denominator in the U(20) entry should read 125,000. The classical natural-log constant rounds to 2.355. Use either zero-based or one-based labels consistently for the ternary obstruction. Keep the relative asymptotic goal separate from a defect exponent or a leading coefficient. A stated theorem and a verified proof are separate evidence categories.
7. **Input soundness.** The lab parser applies parseInt to arbitrary fields and silently reduces residues modulo P. A malformed field such as “3x” becomes 3. A binary word of the wrong length can become a decimal token. Validate the format, require positive integral period, reject nonintegral entries, and display the canonical set. This review did not edit the uploaded lab.

## The Atlas's twenty zones

The names are the original labels from section 11, pages 20–21. The right column gives the concrete test, limitation or related roadmap number. They are research themes of different kinds.

| No. | Zone | Disposition |
| ---: | --- | --- |
| 1 | Everything | Separate the interval maximum, bounded-step density and saturation minimum. See 17, 20, 24. |
| 2 | Anything | Relate entropy, saturation and the proposed countermodel only through stated inequalities. See 20, 26, 28. |
| 3 | All | Fixed k has limiting maximum density zero by Szemerédi. Fixed N has density one for k>N. The two orders of limits differ. |
| 4 | Nothing | Floor counterexample checked. Ceiling repair alone does not imply slow variation. |
| 5 | Opposite | Primary result here. A maximal independent set complements a minimal hitting set. The corresponding sizes reverse under complementation. |
| 6 | Distorted | The periodic word checks give bounded-step densities. For larger integer steps congruent to 0 modulo the period, even one selected residue repeats along a whole progression. |
| 7 | Weird | Preserve the 56/177 escape example as a cutoff observation. Replayed the [24] half-extension obstruction. |
| 8 | Unknown | Exceptional-scale transfer and sharp all-length counting remain unresolved in this record. |
| 9 | Bizarre | No joint renormalization map is supplied by the three scales. Theorem 3.2 gives an actual digit map with hypotheses. |
| 10 | Strange | Use dated source and verification labels for AI-assisted manuscripts. No ranking supplies a proof. |
| 11 | Insane | A possible failure of any chosen formula class requires a counterexample to that exact class. None is claimed. |
| 12 | Psycho | Separate kernel checking, certificate execution, proof review and peer review. |
| 13 | Creepy | Recomputed the cutoff-ratio arithmetic, including the distinct 259/325 and 259/345 blocks. |
| 14 | Unusual | Cyclic modular tests here include repeated residues. The finite-group cap convention can instead require distinct sites. |
| 15 | Uncanny Valley | Small exact examples test a construction. They do not identify its limiting exponent. |
| 16 | Nonsense | Reject any headline claiming a solution of #142 from a relaxation, countermodel or generator. |
| 17 | Illogical | Exclude self-referential answers when asking for an explicit approximation. Keep the valid k=2 little-o variant. |
| 18 | Irrational | Use exact powers for all comparisons in the main result. Decimal approximations are explanatory. |
| 19 | Unreasonable | Track the growth of proof work separately from the strength of a bound. The uniform step uses one induction. |
| 20 | Meta | Keep the baseline, later project work and this paper versioned separately. The same observation is counted once. |

## The roadmap's twenty-eight targets

| No. | Question | Evidence and remaining work |
| ---: | --- | --- |
| 1 | Palomar | Existing packages are candidates. No official entry was confirmed or created. |
| 2 | Formal Conjectures | [Upstream file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean) inspected. Add the nondegenerate range to the main and order-of-magnitude questions. A reflexive choice of answer supplies no explicit formula. No PR was sent. |
| 3 | Standalone paper | The manuscript, PDF and standalone Lean proof are complete for the upper bounds at target 20. The work has not been submitted to an editor. |
| 4 | SoS and CSP sources | Separate AP hypergraphs, generic CSP integrality gaps, positive moment variants, and localizers. This paper uses no SoS lower bound. Full citation audit pending. |
| 5 | Priority | Compared the earlier radix-43 construction and small complete-set literature. No worldwide novelty determination. |
| 6 | Errata and archives | This audit lists corrections. The manifest gives intrinsic content identifiers. No publication, repository release or independent archive receipt for this package was established. |
| 7 | Specification and parsers | Lab input defects above. The new verifier uses literal integer data. DIMACS and binary parser correctness are separate open tasks. |
| 8 | Integer transfer | [Continuous comparison](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/behrend_4c/README.md) and the finite digit lemmas do not alone certify the integer asymptotic coefficient. |
| 9 | Numerical record | The six-stage recursion at 0.5603029834 is reported in the same note. Its proposed integer consequence requires outside review. The [Dossier envelope](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/tower_envelope) reports a later volume in [0.58050965794, 0.58050965873] for its fixed displacement. The integer consequence still depends on the analytic transfer. |
| 10 | Ternary capacity | [Capacity32](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/capacity32/README.md) reports a conditional value above 2.22965686417. Its filling assumption matters. |
| 11 | Higher k | [Staircase](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/p11_staircase/README.md) reports the 3–16 test. It leaves the proposed asymptotic law open. |
| 12 | Order-three Lasserre | [Fourier mixture](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/lasserre_fourier/README.md) proposes linear growth on paper. The full proof has not been replayed. |
| 13 | Order two | [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/interval_l2_13/README.md) reports value 8 at 17 and limiting bracket 384/2687 to below 0.27624251. Exact limit unresolved. |
| 14 | Third-round SA | [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/sa3-angle14/README.md) reports 952/2475 to 7776/20165. The later ten-ratio draft raises the lower endpoint to 9536/24749. Its enumeration passed. Already 952/2475 exceeds 8/21 by 64/17325, so the proposed equality fails under the earlier lower certificate. The stronger draft depends on its own arrangement proof. The actual limit is undetermined. |
| 15 | Second-round SA | The earlier working draft derives (k−1)(k²−3k+3)/(k³−3k²+5k−2). It gives 186/229 at k=7, a case already treated by the Atlas in SA2PrimeResonanceClosure.lean. The exact cancellation checks passed through k=101. The general averaging argument is a paper proof. |
| 16 | Strict level gap | [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/angle16/README.md) gives an eight-site gap of at least 19/6250. Cyclic 23 and 29 remain computer-assisted in that note. |
| 17 | Four cutoff brackets | [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/dflow17/README.md) reports 58/89 at (6,11). Its word has 58 ones. We checked every cyclic start through step 11 and found a step-12 witness starting at index 5. The upper certificate was not rerun. The three original remaining ranges are open in that note. |
| 18 | 212 and 365 | [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/attack18/README.md) strengthens necessary conditions, including at most 51 points of the ternary seed. Neither existence question is settled here. |
| 19 | Breaker first | The snapshot changelog reports threshold 32, with a computer-assisted search. The old range 31–36 is stale. |
| 20 | Saturation | The requested lower exponent above 1/2 is already reported by the [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/saturation_powers/README.md). This paper treats the upper side. The lower and upper exponents are 12/23 and log(3)/log(5) for k=4, and 10/19 and log(20)/log(45) for k=5. A matching exponent is still missing in both cases. |
| 21 | Five-term group caps | The [Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/h5_five) reports a maximum of 70 in both AG(3,5) and the order-125 Heisenberg model of distinct five-term right progressions. The upper exclusion depends on a common reduction and two searches. These were not replayed here. |
| 22 | Coefficients | [Large-stride comparisons](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/adjacent_coefficients/README.md) do not settle unit-stride failures or unimodality. |
| 23 | Doubling | [Atlas](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/angle23/README.md) reports exact interval maxima through 59 and all 42 ratios. The 17 formerly missing rational calculations agree. |
| 24 | Three-term upper | [P9](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/p9/README.md) and the Dossier report a three-point defect in the wording of v3 Theorem 4.9. The proposed coefficient in the repaired bound requires separate review. The proposed estimate retains the sixth-root exponent. No higher-k extension is inferred. |
| 25 | Slow variation | [Exceptional scales](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/exceptional_cutoffs/README.md) gives partial comparisons. Pointwise slow variation remains open here. |
| 26 | Entropy | [Finite stability](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/entropy_stability/README.md) and sampled estimates have different quantifiers from a sharp law for every N. |
| 27 | Adjacent ratios | [Window result](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/adjacent_windows/README.md) obtains upper natural and logarithmic density one for an unspecified index under stated external inputs. The [persistent-gap project](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/persistent_gap_km) separately reports a diverging additive gap at an unnamed fixed length from 3 to 4096. Neither assertion gives full ratio convergence. |
| 28 | Countermodel | [Repaired example](https://github.com/0thernes/erdos-142-atlas/blob/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/angle28/README.md) uses parameters 1/100. The lab uses 0.3. Neither is the actual extremal sequence. |

## What the formal statements establish

For positive n, `fourPrefactor` and `fivePrefactor` return positive L, natural t and w, and an inclusion-maximal free list A in the interval from 0 through n minus 1. The list is duplicate-free. The parameters satisfy

$$
Lb^t \le n,\qquad (2w)^q<3^q L^p,\qquad |A|=wc^t.
$$

The tuples (k,b,c,p,q) are (4,5,3,15,22) and (5,45,20,11,14). The declaration `comparisons` verifies that $c^q>b^p$ in both cases. The real-power conversion is written in the paper. For $a=\log_b c$, positivity gives $p/q<a$ and $L^{p/q}\le L^a$. Hence $|A|<(3/2)(Lb^t)^a\le(3/2)n^a$. This last calculation uses ordinary real analysis outside Lean. No asymptotic statement about the maximum is a consequence of these certificates alone.

## Replay and publication boundary

Use a directory containing the extracted package, with Python 3.9 or later, Node.js and Lean 4.35.0 on the search path. The second invocation also builds a fresh copy of the paper with Tectonic. The TeX source is self-contained.

```sh
python -B verify.py
python -B verify.py --pdf
```

The script verifies manifest entries, matches each printed mask to the Lean list, independently checks the signed steps and four-term intersection table, runs all four JavaScript programs and builds Lean with warnings treated as errors. It copies the input sources into a clean temporary directory. The version-specific dependency reports are checked verbatim. The included run log records one successful run. A regenerated PDF may differ in metadata. The manifest covers the distributed bytes. A hash establishes content identity only when compared with a trusted digest.

**Rights.** The adapted Lean source retains Apache-2.0 and the Atlas attribution. New JavaScript and Python checks use MIT OR Apache-2.0. "CCNY 4.0" is ambiguous. CC BY 4.0 is one possible interpretation for the paper. The paper and review record have no assigned public license in this package.

**External status.** No external submission was made. The Atlas GitHub connection reported read access without push permission. No DOI, Zenodo deposit, Software Heritage archive receipt, Palomar registry number, OpenAIRE indexing, ORCID write, journal acceptance or Bitcoin timestamp is claimed for this work. The ORCID supplied by the author passes the check digit test. Account control was not independently verified. The review record contains private file references and should be kept separate from a public manuscript submission.
