# FAQ - Erdos #142 Atlas

**Is Erdos #142 solved?** No. It asks for an asymptotic formula for r_k(N), the largest
subset of [N] with no non-trivial k-term arithmetic progression. No such formula is
known, not even for k = 3. This repository is a map of the answer's absence.

**What is r_k(N)?** The largest size of a subset of {1,...,N} containing no non-trivial
k-term AP. For k = 3 this is the classical Salem-Spencer problem.

**Why is a prize attached?** Erdos offered 10,000 USD in 1981 for an asymptotic formula
and 1,000 USD in a 1997 source for the related but weaker order-of-magnitude question.
The registry notes the inconsistency as FINDINGS S07.

**What is beta_k(D)?** The largest density of a set of integers containing no k-term AP
whose common difference is at most D. It is the bounded-difference local object: a shift
of finite type whose maximum density is rational and computable.

**What is the sandwich?** beta_k(D) <= delta(L_D) <= (1 + D/L_D) beta_k(D), where
L_D = (k-1)D + 1 and delta(N) = r_k(N)/N. It is the only rigorous bridge between the
bounded-difference world and the unrestricted one.

**What is the Roth escape?** At D = 12 the extremal set is not free of 3-term
progressions - it contains one of difference 13 - while every other cutoff up to 16 has a
genuinely progression-free extremizer. See ATLAS.md section 3.7.

**Why does 56/177 matter?** Because 56/177 - 6/19 = 2/3363: a change of six parts in ten
thousand in density, bought by reorganising the period from 177 to 19.

**Is any 2026 AI-generated paper accepted?** No. The OpenAI manuscript, the Pollard-Codex
manuscript and the Kiral manuscript are labelled by provenance and tier; none has been
digested by a human referee.

**How do I add a finding?** Write seats/<seat>-report.md with the claim table, then run
the merge passes in seats/MERGE_PROTOCOL.md. Never edit another seat's file.

**How do I check the repository against the Build Standard?**
pwsh scripts/Audit-Repo.ps1 -Path . - report only, never blocking.

**Where do I start reading?** README.md, then AGENTS.md, then ATLAS.md. The registers
(FINDINGS.tsv, BOUND_ZOO.csv) are machine-readable companions.
