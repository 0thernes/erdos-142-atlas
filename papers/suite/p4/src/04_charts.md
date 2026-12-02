# Charts of the mathematical data

These two charts redraw tables of [P1] from their source files; they add no data.

![Exact bounded-difference densities $\beta_3(D)$ for $D\le 64$, with the value printed at each drop. Sources: `grok-dossier/beta_ladder/ladder.json` ($1\le D\le 38$), `lab/astra_prefix_crosscheck/cutoff39.md` ($39\le D\le 51$), and `lab/cutoff52-64/` ($52\le D\le 64$) ([P1, Table 1]).](figures/fig_beta3.pdf){width=100%}

![Top-coefficient ratio $\rho(N)=T(N,r-1)^2/(T(N,r-2)T(N,r))$ of the 3-AP independence polynomial, $58\le N\le92$; log-concavity fails where $\rho<1$. Source: `papers/suite/data/lc_table.json` ([P1, Table 6]; rows $N\le70$ from OEIS A334187, rows 71–86 from two independent counters, 87–92 from one).](figures/fig_lc.pdf){width=100%}

# Conflicts and the register

The conflict files hold {{conflicts_unique}} distinct conflicts. Table 9 shows them by type and register status; Figure 11 compares the register at this build with the v0.3.7 baseline (details in [P5]).

<!-- include: generated/t_conflict_types.md -->

![Register status by part at this build, against the number not closed at v0.3.7 (dashed). Source: register inputs.](figures/fig_register.pdf){width=100%}

# Limitations of this map

The map is generated, so it is exactly as accurate as the registers and as the parsing rules above. The owner of a row is inferred from its prefix, not declared; id mentions are matched literally; coverage counts claims, not their importance; and none of the charts measures progress on Erdős's question, which remains open ([P1, §2]).

# References {.unnumbered}

The mathematical sources behind the charted data are cited in [P1]: the bounded-difference model of Raff and Zeilberger [@raffzeilberger2009], and the relaxation hierarchies of Sherali–Adams [@sheraliadams1990] and Lasserre [@lasserre2001].

::: {#refs}
:::
