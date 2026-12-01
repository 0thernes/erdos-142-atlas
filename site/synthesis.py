"""Render the dossier's current results and their provenance."""
import json
from html import escape


def synthesis_html(root, file_url):
    def evidence(path, title):
        if not (root / path).is_file():
            raise ValueError(f"Missing dossier source: {path}")
        return f'<a href="{escape(file_url(path), quote=True)}">{escape(title)}</a>'

    contributors = json.loads((root / "grok-dossier/pages/contributors.json").read_text(encoding="utf-8"))
    items = [
        f'<li><strong>{evidence(lane["source"], lane["name"])}</strong>. {escape(lane["summary"])}</li>'
        for lane in contributors["lanes"]
    ]
    for lane in contributors["no_evidence"]:
        items.append(f'<li><strong>{escape(lane["name"])}</strong> (reported). The director named this '
                     'workstream. Its individual contribution remains unverified in this edition.</li>')

    return (
        '<section class="status current" aria-labelledby="recent-results">'
        '<h2 id="recent-results">Results since the 30 November narrative</h2>'
        '<p><strong>Four-term cutoff 22 (computer-assisted).</strong> A period-78 word gives the lower '
        'bound. The finite certificate gives the matching upper bound and the sharp additive constant '
        '236. Lean proves the block induction under root and transition closure hypotheses. '
        'The full closure check runs in the external verifier. '
        + evidence("lab/cutoff22-future/README.md", "Certificate and verification scope") + '.</p>'
        '<p><strong>Fixed adjacent ratio (derived).</strong> Published estimates imply that for some '
        'fixed <i>j</i> between 3 and 4096, the ratio <i>r</i><sub>j</sub>(<i>N</i>)/'
        '<i>r</i><sub>j+1</sub>(<i>N</i>) tends to zero along a set of upper asymptotic density '
        'at least 1/4094. Lean proves the implication with both analytic estimates as hypotheses. '
        'Identifying an index and proving convergence along all lengths remain open. '
        + evidence("lab/fixed_index_density/README.md", "Quantitative bound, published inputs and Lean statement")
        + '.</p>'
        '<h2 id="research-synthesis">Contributing workstreams</h2>'
        '<ul>' + "\n".join(items) + '</ul><p>'
        + ' · '.join((evidence("CROSS_MODEL.md", "Cross-model register"),
                     evidence("CLAIMS.md", "Claim and evidence register"),
                     evidence("papers/suite/FRONTIER-ADDENDUM.md", "Frontier addendum"),
                     evidence("docs/ERRATA.md", "Errata")))
        + '.</p></section>'
    )
