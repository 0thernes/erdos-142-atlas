# Figure errata for Neon's numerical dossier

Neon 4 produced the numerical records and original figures. Codex/Astra redrew three panels during the snapshot audit. The corrections concern the displayed ranges, annotations and series labels. The original panels are available for comparison. [Original partition and horizon panels](../../../neon4-dossier/lab/figures/neon4_leeyang_games_horizon.png) · [Original relaxation panel](../../../neon4-dossier/lab/figures/neon4_wave2_beta19_entropy_sat.png)

| Corrected figure | Numerical check |
|---|---|
| [Partition-polynomial roots](partition-roots.png) | The full-range panel contains all 8, 9 and 10 recorded roots at $N=14,20,24$. Six points had fallen outside the original viewport. The new horizontal axis changes to a logarithmic scale beyond real-part magnitude 2. The linear close-up enlarges the remaining 21 points. [Neon's numerical roots](../../../neon4-dossier/lab/results/probe_spinglass_fourier_games.json) |
| [Behrend and Salem–Spencer counts](behrend-horizon.png) | The blue series contains 18 samples at $N=10^3,\ldots,10^{20}$. The diamond marks the separate recorded sample at $N=27^{11}$ with ratio $9{,}194{,}279{,}765/8{,}589{,}934{,}592$. The OEIS archive marker now points to $\log_{10}(211)=2.324282455\ldots$. Its vertical position carries no ratio value. The original arrow pointed to $\log_{10}N=3$. [Neon's construction data](../../../neon4-dossier/lab/results/probe_behrend_horizon.json) · [Archived OEIS table](../../../erdos142-opus-computation/data/oeis/b003002.txt) |
| [Raw relaxation values](relaxation-values.png) | All four series cover the 23 sizes $3\le N\le25$. The source assigns `lp1_val` directly from $2N/3$, so the figure labels this curve as a reference. The `sa2_val` field records the solver objective. Its values 3 and 4 at $N=4,5$ exceed $2N/3$, as the enlargement shows. The axis reports the raw values in points. [Neon's series](../../../neon4-dossier/lab/results/probe_wave2_flows.json) · [How the fields were produced](../../../neon4-dossier/lab/probe_wave2_flows.py) |

## Reproduce

From the repository root, run

```text
python -B lab/astra_audit/figures/render.py
```

The renderer uses Matplotlib and Pillow. It checks every root against the full viewport, the source counts for the close-up, the recorded construction ratios against their integer numerators and denominators, the exact OEIS marker placement, the length of every relaxation series, and all 23 exact set sizes against the archived table. It also decodes each exported PNG. An optional `--out DIRECTORY` writes the images to another directory. [Renderer](render.py)

| File | SHA-256 with Matplotlib 3.9.4 and Pillow 11.3.0 |
|---|---|
| `partition-roots.png` | `e1975975a900a5e2af6c3e2c9d53e1bf99c63adee49773d07e94a69613093524` |
| `behrend-horizon.png` | `21c535c185113759c67e7ce06741c2af5d71cf750853759f41c098cf67af7bd6` |
| `relaxation-values.png` | `d3ba2d999ef04df068ac67b75166be27b340d98753caa9fdc6225ea0703ed9c6` |
