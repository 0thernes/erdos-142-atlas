"""Render three figure errata from the original local datasets, checking the plotted values."""

import argparse
import hashlib
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
from PIL import Image


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DATA = ROOT / "neon4-dossier" / "lab" / "results"
BLUE, ORANGE, TEAL, INK = "#255478", "#b94f2b", "#126e63", "#233640"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10.5, "text.color": INK,
                     "axes.labelcolor": INK, "axes.edgecolor": "#74848b",
                     "xtick.color": INK, "ytick.color": INK, "axes.spines.top": False,
                     "axes.spines.right": False, "legend.frameon": False, "axes.axisbelow": True})


def check(ok, message):
    if not ok:
        raise ValueError(message)


def load(name):
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def save(fig, name, out):
    fig.text(.077, .025, "Numerical records by Neon 4   ·   Figure erratum by Codex/Astra",
             size=9, color="#425964")
    path = out / name
    fig.savefig(path, dpi=160, facecolor="white", metadata={"Software": "Codex/Astra figure errata"})
    plt.close(fig)
    with Image.open(path) as im:
        check(im.format == "PNG" and im.width >= 1400 and im.height >= 700, "invalid raster export")
        im.verify()
    print(f"{name}: {hashlib.sha256(path.read_bytes()).hexdigest()}")


def roots(out):
    rows = load("probe_spinglass_fourier_games.json")["P2A_partition_lee_yang"]["rows"]
    fig, (full, detail) = plt.subplots(1, 2, figsize=(11.9, 5.5),
                                      gridspec_kw={"width_ratios": [1.12, 1]})
    fig.subplots_adjust(left=.08, right=.975, bottom=.20, top=.68, wspace=.25)
    fig.suptitle("Zeros of the three finite partition polynomials", x=.077, y=.965,
                 ha="left", fontsize=20, weight="bold")
    full.set_xscale("symlog", linthresh=2)
    full.set_xlim(-450, .5)
    full.set_ylim(-6.45, 6.45)
    full.xaxis.set_major_locator(FixedLocator([-300,-100,-30,-10,-2,0]))
    full.xaxis.set_major_formatter(FuncFormatter(lambda x, _: str(int(x))))
    full.xaxis.set_minor_locator(NullLocator())
    detail.set_xlim(-2.2, .15)
    detail.set_ylim(-.205, .205)
    for axis, title in [(full,"Full range"), (detail,"Near the origin")]:
        axis.set_title(title, loc="left", pad=12, weight="bold")
        axis.axhline(0, color="#839098", lw=.85)
        axis.axvline(0, color="#839098", lw=.85)
        axis.grid(alpha=.16)
    full.set_xlabel("Real part   ·   linear within ±2, logarithmic beyond")
    detail.set_xlabel("Real part   ·   linear scale")
    full.set_ylabel("Imaginary part")
    counts, labels, handles = [], [], []
    for n, color, marker in [(14,BLUE,"o"), (20,ORANGE,"s"), (24,TEAL,"^")]:
        row = next(r for r in rows if r["n"] == n)
        xy = row["roots_xy_numerical"]
        check(len(xy) == row["r3"], "root array length differs from polynomial degree")
        x, y = zip(*xy)
        h = full.scatter(x, y, color=color, marker=marker, s=40, linewidth=.5,
                         edgecolor="white", zorder=3)
        detail_x, detail_y = detail.get_xlim(), detail.get_ylim()
        subset = [(a,b) for a,b in xy if detail_x[0] <= a <= detail_x[1] and detail_y[0] <= b <= detail_y[1]]
        detail.scatter(*zip(*subset), color=color, marker=marker, s=52, linewidth=.5,
                       edgecolor="white", zorder=3)
        check(len(h.get_offsets()) == len(xy) and all(full.get_xlim()[0] < a < full.get_xlim()[1]
              and full.get_ylim()[0] < b < full.get_ylim()[1] for a,b in xy), "full panel clips a root")
        counts.append((len(xy),len(subset)))
        handles.append(h)
        labels.append(f"N = {n}   ({len(xy)} roots)")
    check(counts == [(8,6),(9,7),(10,8)], "root counts changed")
    fig.legend(handles, labels, loc="upper left", bbox_to_anchor=(.072,.878), ncol=3,
               handlelength=1.3, borderaxespad=0)
    save(fig, "partition-roots.png", out)


def horizon(out, oeis):
    record = load("probe_behrend_horizon.json")["P3B_behrend_horizon_exact"]
    envelope = record["decade_envelope_10e3_to_10e20"]
    x = [r["log10_N"] for r in envelope]
    y = [r["behrend_over_salem_spencer"] for r in envelope]
    check(x == list(range(3,21)), "missing decade sample")
    check(all(abs(r["best_behrend_exact"]/r["salem_spencer_exact_at_N"]-v) <= .5e-6
              for r,v in zip(envelope,y)), "rounded decade ratio mismatch")
    cand = record["first_exact_behrend_beating_salem_spencer"]
    cx = math.log10(cand["ambient_N"])
    cy = cand["behrend_exact"]/cand["salem_spencer_exact"]
    check(cand["ambient_N"] == 27**11 and abs(cy-cand["ratio_to_salem_spencer"]) <= .5e-6,
          "candidate record mismatch")
    endpoint = max(oeis)
    check(endpoint == 211 and oeis[endpoint] == 43, "OEIS snapshot boundary changed")
    boundary = math.log10(endpoint)
    fig, ax = plt.subplots(figsize=(10.5,5.5))
    fig.subplots_adjust(left=.095, right=.965, top=.79, bottom=.195)
    fig.suptitle("Behrend and Salem–Spencer counts across scales", x=.077,y=.965,
                 ha="left",fontsize=19,weight="bold")
    ax.set_yscale("log")
    ax.set_xlim(1.75,20.45)
    ax.set_ylim(.085,5.8)
    ax.set_xlabel(r"$\log_{10} N$")
    ax.set_ylabel("Behrend count / Salem–Spencer count")
    ax.grid(axis="y",alpha=.19,which="both")
    ax.axhline(1, lw=1.2, color="#767e82", ls="--")
    ax.text(19.6,1.067,"Parity", ha="right",color="#56666b",size=9)
    series, = ax.plot(x,y, marker="o",ms=4.8,lw=1.7,color=BLUE, label="18 decade samples")
    ax.scatter([cx],[cy], marker="D", color=ORANGE, s=60, zorder=4)
    ax.annotate(r"$N=27^{11}$"+f"   ·   {cy:.4f}×", (cx,cy), xytext=(11.0,2.2),
                color=ORANGE,weight="bold",arrowprops={"arrowstyle":"->","color":ORANGE})
    ax.axvline(boundary,color=TEAL,linestyle=":",lw=1.2)
    annotation=ax.annotate("OEIS table ends at N = 211", xy=(boundary,.30),xycoords=("data","axes fraction"),
                           xytext=(3.65,.40),textcoords=("data","axes fraction"),color=TEAL,fontsize=9.5,
                           bbox={"facecolor":"white","edgecolor":"none","pad":1.2},
                           arrowprops={"arrowstyle":"->","color":TEAL})
    check(annotation.xy[0] == math.log10(211) and len(series.get_xdata()) == 18, "sample or cutoff placement mismatch")
    fig.legend(*ax.get_legend_handles_labels(), loc="upper left", bbox_to_anchor=(.072,.875), borderaxespad=0)
    save(fig,"behrend-horizon.png",out)


def relaxation(out, oeis):
    records = load("probe_wave2_flows.json")["sa2_sos2_hierarchy_F31"]["rows_N3_25"]
    ns = [r["n"] for r in records]
    check(ns == list(range(3,26)), "missing N in relaxation series")
    check(all(abs(r["lp1_val"]-2*r["n"]/3) < .5e-6 and r["sos2_proven_lb"] == r["n"]/2
              and r["r3_exact"] == oeis[r["n"]] for r in records), "source field check failed")
    exceptions = [r["n"] for r in records if abs(r["sa2_val"] - 2*r["n"]/3) > .5e-6]
    check(exceptions == [4,5], "exception set changed")
    fig, (ax,zoom) = plt.subplots(1,2,figsize=(11.9,5.6),gridspec_kw={"width_ratios":[1.8,1]})
    fig.subplots_adjust(left=.075,right=.973,top=.69,bottom=.18,wspace=.22)
    fig.suptitle("Raw relaxation values and exact set sizes", x=.077,y=.965,
                 ha="left",fontsize=20,weight="bold")
    specs = [
        ("sa2_val","Recorded SA₂ value",ORANGE,"-","s",1.6,5.5),
        ("lp1_val",r"$2N/3$ reference",INK,":",None,2.2,0),
        ("sos2_proven_lb",r"$N/2$ floor",TEAL,"--",None,1.6,0),
        ("r3_exact",r"Exact $r_3(N)$",BLUE,"-","o",1.4,3.4),
    ]
    for axis, rows, title in [(ax,records,"All 23 recorded sizes"),(zoom,records[:4],"Detail at N = 3–6")]:
        xx = [r["n"] for r in rows]
        for key,label,col,ls,mk,lw,ms in specs:
            axis.plot(xx,[r[key] for r in rows],label=label,color=col,linestyle=ls,marker=mk,
                      ms=ms,lw=lw,markerfacecolor="white" if key=="sa2_val" else col)
        axis.grid(axis="y",alpha=.19)
        axis.set_title(title,loc="left",weight="bold",pad=12)
        axis.set_xlabel("Interval size N")
        check(all(len(s.get_ydata())==len(rows) for s in axis.lines), "series length mismatch")
    ax.set_ylabel("Value (points)")
    ax.set_xlim(2.5,25.5)
    zoom.set_xlim(2.8,6.2)
    zoom.set_xticks([3,4,5,6])
    zoom.set_ylim(1.3,4.55)
    fig.legend(*ax.get_legend_handles_labels(),loc="upper left", bbox_to_anchor=(.071,.878),
               ncol=4,handlelength=2,borderaxespad=0)
    save(fig,"relaxation-values.png",out)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,default=HERE)
    out=parser.parse_args().out
    out.mkdir(parents=True,exist_ok=True)
    table=ROOT / "erdos142-opus-computation" / "data" / "oeis" / "b003002.txt"
    oeis=dict(tuple(map(int,line.split())) for line in table.read_text(encoding="utf-8").splitlines()
              if line.strip() and not line.lstrip().startswith("#"))
    roots(out)
    horizon(out,oeis)
    relaxation(out,oeis)
