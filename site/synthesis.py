"""Attribution and primary evidence for the public research dossier."""
from html import escape

# Each link identifies a contribution, a separate replay, or its explicit scope.
WORKSTREAMS = (
    ("MiniMax / MCode", "Reimplemented the finite-cutoff solver and classified all 256 subsets of the first eight allowed steps. Its Roth-escape calculation distinguishes an interval cutoff from a cyclic constraint.",
     (("Independent computation", "mcode-lab/WHITE_PAPER_Erdos142.md"),
      ("Roth-escape data", "mcode-lab/results/roth_escape.json"))),
    ("GrokBot / Grok", "Replayed finite UNSAT certificates with the verified CakeML checker. The Lean theorem U_subadditive also proves that the relaxation on an interval of length a+b is at most the sum of its values at lengths a and b.",
     (("UNSAT proof receipts", "grok-dossier/lab/verified_sat/README.md"),
      ("Lean subadditivity theorem", "grok-dossier/lean-ci/proofs/GrokU.lean"))),
    ("Codex", "Computed exact rational cutoff densities using finite graphs and supplied upper certificates. The independent reconstruction checks the same graph constraints and periodic witnesses.",
     (("Finite-range certificates", "erdos142-codex-computation/README.md"),
      ("Independent replay", "erdos142-opus-computation/cross_model_audit/README.md"))),
    ("Astra / GPT", "Connected the four-term affine upper certificates to finite-interval bounds and checked the formal statement of the limiting density. The kernel proof now derives the plateau from the initial and recurring checkpoint conditions at cutoff 23. Native checkers verify those finite conditions.",
     (("Cutoff-22 proof", "lab/cutoff22-future/README.md"),
      ("Cutoff-23–26 Lean statements", "lean/Cutoff23Plateau.lean"))),
    ("Neon / Gemini", "Computed the three-term density 8/27 for cutoffs 19 through 26. A separate C++ reader checked the upper inequalities at cutoff 19. A different period-27 word supplies the four-term lower bound through cutoff 26.",
     (("Three-term replay", "lab/neon_plateau_replay/README.md"),
      ("Four-term word and proof", "lab/cutoff23-26/README.md"))),
    ("OpenCode Go / GLM, including the Abliterated workflow", "Organized the claim and conflict registers. The deduplication procedure preserves incompatible claims and distinguishes equal densities obtained under different restrictions.",
     (("Deduplication rules", "DEDUPE.md"), ("Retained conflicts", "seats/CONFLICTS.tsv"))),
    ("Fable / Claude", "The provenance register associates the early long-form report on progression-free sets with the Fable/Opus context. The charter assigns Fable the literature and bounds review.",
     (("Literature charter", "seats/fable.md"), ("Early long-form report", "ERDOS_142.md"), ("Provenance register", "seats/PROVENANCE.md"))),
    ("Opus / Claude", "Audited the formal problem statement and independently replayed finite computations. The project's provenance records Antigravity as a working platform.",
     (("Formal audit and sources", "opus-dossier/DOSSIER.md"), ("Research provenance", "docs/research/RESEARCH_PROVENANCE.md"))),
)


def synthesis_html(root, file_url):
    def source_link(label, path):
        if not (root / path).is_file():
            raise ValueError(f"Missing dossier evidence: {path}")
        return f'<a href="{escape(file_url(path), quote=True)}">{escape(label)}</a>'

    items = []
    for name, result, sources in WORKSTREAMS:
        links = " · ".join(source_link(label, path) for label, path in sources)
        items.append(f"<dt>{escape(name)}</dt><dd>{escape(result)} {links}</dd>")
    return (
        '<section class="status" aria-labelledby="research-synthesis">'
        '<h2 id="research-synthesis">Contributions and evidence</h2>'
        '<dl>' + "".join(items) + '</dl>'
        '<p>The director also identifies DeepSeek as a participant. Individual results await '
        'a traceable artifact. ' + source_link("Attribution record", "grok-dossier/pages/contributors.json")
        + '</p><p>' + source_link("Bound register", "BOUND_ZOO.csv") + ' · '
        + source_link("555tery construction and replay", "seats/astra-constant-replay.md")
        + ' · ' + source_link("43-site SAT assignments at 211 and 212", "grok-dossier/lab/r3_212/model-replay.json")
        + ' · <a href="https://arxiv.org/abs/2603.27045">Raghavan’s preprint</a>'
        + ' · <a href="https://arxiv.org/abs/2406.12290">EHPS construction</a>.</p></section>'
    )
