"""Render the dossier's research update from the public attribution register."""
import csv
import json
import re
from html import escape
from notation import notate


# The register supplies the contributor names. Each example points to the
# particular work product that supports its text, rather than a model profile.
EXAMPLES = {
    "Codex": ("Its finite-range computation reproduced 24 published densities and supplied a period-177 witness for the three-term cutoff 12.",
              "erdos142-codex-computation/README.md", "Certificates and prior results"),
    "MiniMax (MCode)": ("A separate solver and witness checker reproduced the 24 values. Taking every subset of the steps 1 through 8 in turn as the forbidden differences, it found 54 families with density 4/9 and 202 above it.",
                        "seats/mcode-report.md", "Independent implementation report"),
    "Neon (Gemini)": ("The Neon 4 computation gave density 8/27 for three-term cutoffs 19 through 26. A separate C++ replay checked the upper bound at 19 and the same period-27 word through 26.",
                      "lab/neon_plateau_replay/README.md", "Plateau replay"),
    "Astra (GPT)": ("The four-term cutoff-22 result pairs a period-78 construction with an upper certificate valid at every interval length. Both give limiting density 16/39.",
                    "lab/cutoff22-future/README.md", "Cutoff-22 certificate"),
    "Grok / Grok Bot": ("GrokBot recorded SAT proof checks for finite interval upper bounds. Its Lean proof places every progression-free indicator inside the second-round Sherali–Adams relaxation, so r₃(N) ≤ U(N) for every N. It also proves U(a+b) ≤ U(a)+U(b). Together with the two base bounds these prove Lemma 5.12.",
                       "grok-dossier/lean-ci/proofs/GrokU.lean", "Both inequalities and the proof of Lemma 5.12"),
    "Fable": ("The early Fable research seat covered literature and bound comparisons, including which logarithmic losses each statement retains. The provenance record identifies the earlier long report as shared Fable/Opus context.",
              "seats/PROVENANCE.md", "Seat and prior-work record"),
    "Opus (Claude)": ("The later FO findings identified a logical gap in the proposed formal target. Allowing the unknown answer function to equal the extremal function itself makes the asymptotic-equivalence requirement trivial.",
                      "seats/opus-report.md", "FO01 and its formal witness"),
    "OpenCode Go / GLM / abliterated GLM": ("The GLM workstream reconciled claims from several research records and documented disagreements. Its source audit also identifies which computations were independent implementations and which reused a solver.",
                                          "docs/research/RESEARCH_PROVENANCE.md", "Research provenance audit"),
}

ADDITIONAL_SOURCES = {
    "MiniMax (MCode)": [("mcode-lab/results/roth_escape.json", "Roth-escape data")],
    "Grok / Grok Bot": [("grok-dossier/lab/verified_sat/README.md", "UNSAT checker receipts"),
                        ("grok-dossier/certs/cyclic_k4_d22/results.jsonl", "Fixed-period SAT check excluding weight 15 at period 35")],
    "Codex": [("erdos142-opus-computation/cross_model_audit/README.md", "Independent reconstruction")],
    "Astra (GPT)": [("lean/Cutoff23Plateau.lean", "Checkpoint theorem for cutoffs 23–26"),
                    ("lab/cutoff23-26/README.md", "The upper certificate that also bounds cutoffs 27–34")],
    "OpenCode Go / GLM / abliterated GLM": [("DEDUPE.md", "Reconciliation rules"), ("seats/CONFLICTS.tsv", "Disagreements")],
    "Fable": [("seats/fable.md", "Literature and proof-analysis charter")],
    "Opus (Claude)": [("opus-dossier/lean/Opus142Vacuity.lean", "Formal witness")],
}


def period_example(root, link):
    path = "neon4-dossier/tsotchke-bridge/results/beta4_D11_24_ladder.csv"
    with (root / path).open(encoding="utf-8", newline="") as stream:
        row, = (row for row in csv.DictReader(stream) if row["D"] == "23")
    word = row["witness"]
    if len(word) != 27 or set(word) != {"0", "1"} or word.count("1") != 11:
        raise ValueError("The cutoff-23 witness no longer has the stated period length and weight.")
    # Test the repeated word across its boundary as well as inside one period.
    for step in range(1, 27):
        if any(all(word[(start + j * step) % 27] == "1" for j in range(4)) for start in range(27)):
            raise ValueError(f"The displayed periodic witness has a forbidden progression of step {step}.")
    positions = [str(i) for i, bit in enumerate(word, 1) if bit == "1"]
    cells = "".join(f'<li class="{"occupied" if bit == "1" else "empty"}">{i}</li>'
                    for i, bit in enumerate(word, 1))
    return (
        '<figure class="period-example"><ol aria-hidden="true">' + cells + '</ol>'
        '<figcaption>One period of the lower-bound construction. Filled cells are occupied at positions '
        + ", ".join(positions) + '. Read across each row, then repeat all 27 sites. At step 27, the same occupied site '
        'in four successive copies gives a forbidden progression. '
        + link(path, "Original search table") + '.</figcaption></figure>'
    )


def period35_figure(root, file_url):
    source = "lab/cutoff27-period35/README.md"
    word, = re.findall(r"^([01]{35})$", (root / source).read_text(encoding="utf-8"), re.M)
    support = [i for i, bit in enumerate(word) if bit == "1"]
    if len(support) != 14 or any(
        all(word[(a + j*d) % 35] == "1" for j in range(4))
        for a in support for d in range(1, 35)
    ):
        raise ValueError("The displayed period-35 witness fails its weight or progression check.")
    cells = "".join(f'<li class="{"occupied" if bit == "1" else "empty"}">{i}</li>'
                    for i, bit in enumerate(word))
    return (
        '<section id="period-35"><h2>The 35-site construction for four-term progressions</h2>'
        '<p>For every cutoff from 27 through 34, the exact limiting density is <strong>2/5</strong> '
        '(closing the former 1/135 gap below 11/27, where exhaustive search of periods through 81 '
        'already gave 2/5). Dual Rust and Go raw 81-bit verifiers together with 5-kernel Lean '
        '<code>Cutoff27Plateau.lean</code> prove the sharp all-length bound 5 f<sub>4,D</sub>(n) ≤ 2n + 32; '
        'the next open four-term cutoff is 35 (period-55 lower witness 21/55 through cutoff 54).</p>'
        '<figure class="period-example"><ol aria-hidden="true" style="grid-template-columns:repeat(7,minmax(0,1fr))">'
        + cells + '</ol><figcaption>Read the five rows from left to right and repeat all 35 sites. '
        'The filled sites, numbered from zero, are ' + ", ".join(map(str, support))
        + '. They occupy 14/35 = 2/5 of each period. For every positive step through 34, at least one '
        'site of each four-term progression is empty. At step 35, the sites 0, 35, 70 and 105 '
        'are all occupied. '
        + f'<a href="{escape(file_url(source), quote=True)}">Witness, Lean proof and search receipts</a> · '
        + f'<a href="{escape(file_url("lab/cutoff27-34/README.md"), quote=True)}">Exact 2/5 upper closure and 5-kernel Lean proof</a>.'
        '</figcaption></figure></section>'
    )


def synthesis_html(root, file_url):
    register_path = "grok-dossier/pages/contributors.json"
    register = json.loads((root / register_path).read_text(encoding="utf-8"))

    def link(path, label):
        if not (root / path).is_file():
            raise ValueError(f"Missing research source: {path}")
        return f'<a class="fileref" href="{escape(file_url(path), quote=True)}">{notate(label)}</a>'

    items = []
    for row in register["lanes"]:
        name = row["name"]
        summary, path, caption = EXAMPLES.get(name, (row["contributed"], register_path, "Contributor record"))
        citations = dict([(path, caption), *ADDITIONAL_SOURCES.get(name, [])])
        citations.setdefault(row["source"], "Workstream record")
        for title, target in row["references"]:
            citations.setdefault(target, title)
        links = [link(target, title) for target, title in citations.items()]
        items.append(f"<li><strong>{escape(name)}.</strong> {notate(summary)} {' · '.join(links)}.</li>")
    platform = ", ".join(item["name"] for item in register["platforms_not_separate_lanes"])
    unassigned = ", ".join(item["name"] for item in register["no_evidence"])
    notes = []
    if platform:
        notes.append(f"The register identifies {escape(platform)} as a research platform. The FO report names the host used for that work.")
    if unassigned:
        notes.append(f"The director also credits {escape(unassigned)}. The public attribution register has yet to identify a mathematical result from that workstream.")
    return (
        '<section id="research-synthesis" aria-labelledby="research-contributors"><h2 id="research-contributors">Research contributions and evidence</h2>'
        '<p>For a fixed cutoff D, forbid only progressions whose positive common difference is at most D. '
        'A periodic word can then supply a lower bound. To prove an exact density, a second argument must bound '
        'every permitted word, including those that never repeat. The unrestricted problem allows every positive '
        'step that fits in the interval.</p>'
        '<p>For four-term progressions at cutoffs 23 through 26, a period-27 word with 11 occupied positions '
        'supplies the lower bound. Upper certificates give 27 times the maximum count on an interval of length n '
        'at most 11n + 166. Dividing by 27n and taking the limit gives 11/27 in both directions. '
        + link("lab/cutoff23-26/README.md", "Read the witness, bounds and replay") + '. '
        'The Lean theorem proves the implication from the checkpoint obligations. The numerical traversal of the '
        'deposited checkpoint data supplies the separate computer-assisted part.</p>'
        + '<p><strong>Four-term cutoff 22 (computer-assisted).</strong> The period-78 word and the affine '
        'upper certificate give density 16/39. The sharp additive constant is 236. Lean verifies the '
        'block induction under root and transition closure hypotheses. The full closure check runs in the '
        'external verifier. ' + link("lab/cutoff22-future/README.md", "Upper certificate and formal scope") + '.</p>'
        '<p><strong>Fixed adjacent ratio (derived).</strong> Published estimates imply that for some fixed '
        '<i>j</i> between 3 and 4096, the ratio <i>r</i><sub>j</sub>(<i>N</i>)/<i>r</i><sub>j+1</sub>(<i>N</i>) '
        'tends to zero along a set of upper asymptotic density at least 1/4094. Lean proves the implication '
        'with the two analytic estimates as hypotheses. Identifying such an index and proving convergence '
        'along all lengths remain open. ' + link("lab/fixed_index_density/README.md", "Published inputs and Lean statement")
        + '.</p><p><strong>Four-term cutoffs 27 through 34 (computer-assisted + 5-kernel Lean).</strong> '
        'The 35-site word with 14 occupied positions gives density 2/5, and dual Rust/Go checkpoint '
        'verifiers (12,892 checkpoints, 2,364,977,034 visits) plus native Lean <code>ReplayBlocks27.lean</code> '
        'and 5-kernel <code>Cutoff27Plateau.lean</code> now close the exact density at <strong>2/5</strong> '
        'with sharp bound 5<i>f</i><sub>4,D</sub>(<i>n</i>) ≤ 2<i>n</i> + 32 (closing the former 1/135 gap below 11/27; '
        'next open cutoff 35, period-55 lower witness 21/55). '
        + link("lab/cutoff27-34/README.md", "Exact 2/5 closure and replay") + ' · '
        + link("lab/cutoff27-period35/README.md", "Periodic witness and period-81 receipts")
        + '. A separate proof splits a 54-site word into three 18-site residue classes (bound 21 in Lean; exact period-54 maximum 18). '
        + link("lab/cutoff27-period54/README.md", "Period-54 Lean bound and SAT traces")
        + '.</p><p><strong>v0.22.0 (Edition 10.0): Complete Closed Half-Plane Lasserre Linear Blindness, Complete 16-Orbit Order-64 Classification, Exact Higher-k Rook–Følner &amp; Cyclic Closures, and Unconditional All-N 4-AP Avoider–Enforcer.</strong> '
        'In Lasserre/SoS relaxations, <code>Lasserre2LinearBarrier.lean</code> (N/16, rational N/10), <code>HigherOrderLasserreBarrier.lean</code> (2/7 for k ≥ 2r and bounded-codegree k ≥ r+2), and <code>CriticalLasserreLinearBarrier.lean</code> (critical diagonal k = r+1 for all r ≥ 3 via vertex-completion boosting and ⌈r/2⌉ ≥ 2 cross-partition rigidity; 6 Lean kernels, 4,470 decls + standalone Palomar packages) unconditionally seal L<sub>r</sub><sup>+</sup>(H<sub>k</sub>(N)) = Ω<sub>r,k</sub>(N) across the entire closed half-plane k ≥ max(3, r+1), while exhibiting a sharp (2,3) pair-level obstruction at L<sub>3</sub>(H<sub>3</sub>). '
        'In finite groups, 6-kernel zero-LRAT <code>Order64Exponent4Classification.lean</code> (+ O(log n) BTree <code>Order64OrbitTables.lean</code>) partitions all 102,942 valid central-N<sub>8</sub> order-64 exponent-4 groups (of 262,144 cocycles) into 16 pairwise-distinct GL(3,2)-orbits: 14 achieve α<sub>4</sub> = 36 (including 4/4 rank-3 bounce refuting commutator-rank monotonicity), exactly 2 rank-2 orbits (#7 and #11 ≅ Twist2) drop to 34, 35-gap impossibility holds, and Twist2 = 34 is proved purely algebraically without LRAT, joining 11/11 order-64 abelian optima, H<sub>5</sub> = 42, infinite (ℤ/4ℤ)<sup>n</sup> / D<sub>2n</sub> / Q<sub>4n</sub> laws, and the 51-group order-32 non-abelian atlas. '
        'In Sherali–Adams, <code>RookFolnerExactExt.lean</code> extends exact Q6 = 6/13 and <code>RookFolnerSA.lean</code> to exact SA<sub>2</sub>(H<sub>6</sub>) = 105/136 and SA<sub>2</sub>(H<sub>8</sub>) = 301/358, tightens SA<sub>2</sub>(H<sub>7</sub>) ∈ [186/229, 13/16], sharpens SA<sub>3</sub>(H<sub>3</sub>) ≤ 848/2177 &lt; 46/117 &lt; 2/5, and proves exact cyclic AGL(1, 𝔽<sub>p</sub>) limits on ℤ<sub>11</sub> and ℤ<sub>13</sub>. '
        'In positional games, cutoffs, and saturation, 8-shard <code>AvoiderEnforcerK4Unconditional.lean</code> discharges N = 16 for a 100% unconditional all-N 4-AP Avoider–Enforcer classification, <code>CutoffFrontierV021.lean</code> + C++20/Safe Rust break open plateaus at k = 3 (D = 85), k = 4 (D = 35), and k = 5 (D = 25), and <code>HigherKSaturation.lean</code> proves universal prime-k s<sub>p</sub>(p<sup>t</sup>) ≤ (p−1)<sup>t</sup> + exact s<sub>5</sub>(1–42), s<sub>6</sub>(1–35) (188 default Lean targets, 462 proved-tier files, 305 lean_lib, 9,695 proved-tier theorems, 0 sorry). '
        + link("lean/CriticalLasserreLinearBarrier.lean", "Closed Half-Plane Lasserre") + ' · '
        + link("lean/Order64Exponent4Classification.lean", "16-Orbit Order-64 Classification") + ' · '
        + link("lean/RookFolnerExactExt.lean", "Rook–Følner SA Ext") + ' · '
        + link("lean/AvoiderEnforcerK4Unconditional.lean", "Unconditional 4-AP AE") + ' · '
        + link("papers/journal/INDEX.md", "7 Single-Topic Journal Papers") + ' · '
        + link("lab/v022_frontier_chain/README.md", "7-Language v0.22.0 Chain")
        + '.</p><p><strong>Finite table arithmetic (proof-checked).</strong> Lean compares 13 affine bounds '
        'with the recorded values at all 212 lengths from 0 through 211. It also checks the strict arithmetic '
        'comparison at lengths 45 through 210. Using these calculations as statements about the extremal '
        'function requires the recorded values to agree with the true maxima. '
        + link("grok-dossier/lean-ci/proofs/GrokCor54.lean", "Table, comparison theorems and hypotheses")
        + '.</p><p><strong>SAT replay, December 1 (computer-assisted).</strong> All 312 finite interval '
        'proofs and all 26 cyclic proofs were regenerated. Their LRAT digests matched the archive, and '
        'the independent checker accepted each proof. The finite replay also checked all 326 lower '
        'witnesses. ' + link("grok-dossier/lab/verified_sat/replay-2026-12-01/README.md", "Finite intervals")
        + ' · ' + link("grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md", "Cyclic periods 23–48")
        + '.</p><p><strong>Scientific errata.</strong> The pair {3, 5} has three completions to a '
        'three-term progression in {1, …, 7}. Counting occupied pairs in progressions with one missing '
        'site repairs the lower bound for the minimum size of a maximal set. At four terms, a maximal '
        'set of size <var>s</var> in an interval of length <var>N</var> satisfies <var>N</var> ≤ '
        '<var>s</var><sup>2</sup>. A separate five-site example corrects the remainder estimate '
        'in a linear relaxation. ' + link("lean/SaturationIncidence.lean", "Lean incidence theorem")
        + ' · ' + link("papers/suite/ERRATA-2026-12-01.md", "Proofs and finite controls")
        + '.</p><p><strong>Counting progression-free subsets (computer-assisted).</strong> '
        'At length 58 the top three recorded coefficients of the independence polynomial are 34,226, 187 and 2. '
        'Log-concavity would require 187² ≥ 34,226 × 2, but 34,969 is smaller than 68,452. '
        'Lean checks the arithmetic on the supplied counts at lengths 58, 59, 63, 64, 65 and 74. '
        'The enumerations that produced the counts remain separate evidence. '
        + link("grok-dossier/lean-ci/proofs/GrokLogConcave.lean", "Six coefficient comparisons")
        + ' · ' + link("grok-dossier/certs/check_lc_certs.py", "Coefficient and certificate cross-check")
        + '.</p>' + period_example(root, link) +
        '<details open><summary>Contributors and their work</summary><ul>' + "\n".join(items) +
        '</ul><p>' + ' '.join(notes) + ' ' + link(register_path, "Attribution register") + '.</p></details>'
        '<p>' + link("CLAIMS.md", "Claim register") + ' · ' + link("CROSS_MODEL.md", "Cross-model register")
        + ' · ' + link("papers/suite/FRONTIER-ADDENDUM.md", "Frontier addendum")
        + ' · ' + link("docs/ERRATA.md", "Errata") + ' · ' + link("BOUND_ZOO.csv", "Bound register") + ' · '
        + link("seats/astra-constant-replay.md", "555tery construction and local Lean replay") + ' · '
        + link("grok-dossier/lab/r3_212/model-replay.json", "Finite SAT assignments at 211 and 212")
        + ' · <a href="https://arxiv.org/abs/2603.27045">Raghavan’s preprint</a>'
        + ' · <a href="https://arxiv.org/abs/2406.12290">EHPS construction</a>.</p></section>'
    )
