"""Plot the exact three-term data in half_extension.json with Matplotlib."""

import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator


root = Path(__file__).resolve().parent
rows = [r for r in json.loads((root / "half_extension.json").read_text()) if r["k"] == 3]
example = next(row for row in rows if row["m"] == 14)
teal, rust, ink = "#09736a", "#a34d2a", "#172e3a"
fig, (ax, bars) = plt.subplots(2, 1, figsize=(8, 5.2), height_ratios=(1, 2.4),
                               layout="constrained")
for level, points, color in [(1, example["witness_per_total"]["9"]["full"], rust),
                              (0, example["full_witness"], teal)]:
    ax.scatter(range(1, 29), [level] * 28, marker="s", s=35, color="#e2e7e9")
    ax.scatter(points, [level] * len(points), marker="s", s=58, color=color)
ax.axvline(14.5, color=ink, ls=":", lw=1)
ax.set(yticks=[0, 1], yticklabels=["Global optimum  ·  11", "Frozen left half  ·  9"],
       xticks=[1, 7, 14, 21, 28], ylim=(-0.48, 1.48))
ax.set_title("Two ways to occupy [28] without a three-term progression", loc="left",
             fontsize=12, weight="bold", color=ink)
lengths = [row["m"] for row in rows]
best = [max(map(int, row["completion_histogram"])) for row in rows]
worst = [min(map(int, row["completion_histogram"])) for row in rows]
bars.fill_between(lengths, worst, best, color="#f5dccf", label="Range over optimal left halves")
bars.plot(lengths, worst, lw=0.8, color=rust)
bars.plot(lengths, best, marker="s", ms=3, lw=1.2, color=rust, label="Best total with an optimal left half")
bars.plot(lengths, [row["full_optimum"] for row in rows], color=teal, marker="o", ms=4,
          lw=1.6, label="Unrestricted total")
bars.set(xlabel="Half-length m", ylabel="Points retained on [2m]", xticks=[1, 4, 8, 12, 16, 20])
bars.yaxis.set_major_locator(MaxNLocator(integer=True, nbins=6))
bars.grid(axis="y", color="#d9e3e5", lw=0.6)
bars.legend(loc="upper left", frameon=False, fontsize=8)
for axis in (ax, bars):
    axis.spines[["top", "right", "left"]].set_visible(False)
    axis.tick_params(length=0, pad=5, labelsize=9, colors=ink)
fig.savefig(root / "half-extension.png", dpi=180, facecolor="white")
