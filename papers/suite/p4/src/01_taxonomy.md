# Taxonomy

## The repository

Figure 1 sorts the repository into five lanes: the canonical atlas (the four registers, the lab, scripts, Lean, docs), the seat dossiers, the prior work kept in place, the papers, and the standards and checks. Table 1 counts tracked files by top-level directory.

![Repository taxonomy by lane. Generated from `papers/suite/tools/suite_data.py` (graphviz); file counts from `git ls-files`.](figures/fig_taxonomy.pdf){width=100%}

<!-- include: generated/t_inventory.md -->

## The research space

The atlas divides the possibility space of #142 into *zones* (lenses on the problem), *bounds* (every published or computed bound with its shape and label) and *portals* (adjacent problems with a stated distance and risk). At this build there are {{zones_rows}} zones, {{bound_zoo_rows}} bound-zoo rows and {{portals_rows}} portals.

<!-- include: generated/t_zones.md -->

<!-- include: generated/t_zoo.md -->

<!-- include: generated/t_portals.md -->

## The finding classes

Every register row has one of ten classes (`AGENTS.md`): bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot; and one of nine labels: verified, proof-checked, paper-only, computer-assisted, conjecture, speculation, reported, derived, unverified ([P2, §1] defines them). Table 5 and Figure 2 cross the two.

<!-- include: generated/t_class_label.md -->

![Findings register, class by label. Source: `FINDINGS.tsv`.](figures/fig_class_label.pdf){width=100%}
