"""inductive.py -- what the exact values of r_k(N) do and do not say about asymptotics.

For k=3 (OEIS A003002, n<=211; our own exact recomputation covers n<=152) and,
lighter, k=4 (A003003, n<=142) and k=5 (A003004, n<=115):
  * table N, r, r/N, L=ln(N/r), L/sqrt(ln N), L/(ln N)^(1/9), ln L/ln ln N
  * least-squares fits of the deficit L(N):
      A  L = a sqrt(lnN) + b lnlnN + c          (Behrend-shape + loglog)
      A0 L = a sqrt(lnN) + c
      B  L = a (lnN)^theta                     (nonlinear)
      C  L = a lnN + b                          (power law r = e^-b N^(1-a))
      C3 L = (1 - log2/log3) lnN + b            (Szekeres exponent fixed)
      K  L = a (lnN)^(1/9) + c                  (Kelley-Meka/Bloom-Sisask shape)
      R  L = a lnlnN + c                        (r = N/(lnN)^a, Roth/Bloom-Sisask-2020 shape)
    on all N in [Nmin, Nmax] and on the 'jump points' (first N with each r value),
    with residuals, OLS standard errors (caveat: residuals are deterministic),
    out-of-sample error on the top 20% of N, sensitivity to Nmin/Nmax,
    a design-matrix collinearity diagnosis, and extrapolations compared with
    construction lower bounds (base-3, Behrend) that any true model must respect.
Usage: py -3.12 -I src/inductive.py
"""
import csv
import json
import math
import os

import numpy as np
from scipy.optimize import curve_fit

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(ROOT, "results")
OEIS = os.path.join(ROOT, "data", "oeis")
SZ = 1.0 - math.log(2) / math.log(3)


def read_bfile(path):
    vals = {}
    with open(path) as fh:
        for line in fh:
            if line.strip():
                a, b = line.split()
                vals[int(a)] = int(b)
    return vals


def design(name, lnN):
    lnln = np.log(lnN)
    if name == "A":
        return np.column_stack([np.sqrt(lnN), lnln, np.ones_like(lnN)]), ["a_sqrt", "b_loglog", "c"]
    if name == "A0":
        return np.column_stack([np.sqrt(lnN), np.ones_like(lnN)]), ["a_sqrt", "c"]
    if name == "C":
        return np.column_stack([lnN, np.ones_like(lnN)]), ["a_lnN", "b"]
    if name == "K":
        return np.column_stack([lnN ** (1.0 / 9.0), np.ones_like(lnN)]), ["a_ln19", "c"]
    if name == "R":
        return np.column_stack([lnln, np.ones_like(lnN)]), ["a_loglog", "c"]
    raise ValueError(name)


def ols(X, y):
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    res = y - X @ beta
    dof = max(1, len(y) - X.shape[1])
    s2 = float(res @ res) / dof
    cov = s2 * np.linalg.pinv(X.T @ X)
    se = np.sqrt(np.maximum(np.diag(cov), 0))
    return beta, se, res, float(np.linalg.cond(X))


def model_predict(name, params, lnN):
    if name == "B":
        a, th = params
        return a * lnN ** th
    if name == "C3":
        return SZ * lnN + params[0]
    X, _ = design(name, np.atleast_1d(lnN))
    return X @ np.asarray(params)


def fit(name, lnN, L):
    if name == "B":
        p, cov = curve_fit(lambda x, a, th: a * x ** th, lnN, L, p0=[0.5, 0.5], maxfev=20000)
        res = L - p[0] * lnN ** p[1]
        return list(map(float, p)), list(map(float, np.sqrt(np.diag(cov)))), res, None, ["a", "theta"]
    if name == "C3":
        b = float(np.mean(L - SZ * lnN))
        res = L - (SZ * lnN + b)
        se = float(np.std(res, ddof=1) / math.sqrt(len(L)))
        return [b], [se], res, None, ["b"]
    X, names = design(name, lnN)
    beta, se, res, cond = ols(X, L)
    return list(map(float, beta)), list(map(float, se)), res, cond, names


MODELS = ["A", "A0", "B", "C", "C3", "K", "R"]


def analyse(k, r, Nmin, include_table):
    Ns = np.array([n for n in sorted(r) if n >= Nmin], dtype=float)
    rv = np.array([r[int(n)] for n in Ns], dtype=float)
    lnN = np.log(Ns)
    L = np.log(Ns / rv)
    Nmax = int(Ns.max())
    jumps = [n for n in sorted(r) if n >= Nmin and n - 1 in r and r[n] > r[n - 1]]
    ji = np.array([np.where(Ns == j)[0][0] for j in jumps])
    out = {"k": k, "N_range": [int(Ns.min()), Nmax], "n_points": len(Ns), "n_jump_points": len(jumps)}
    # coordinate ranges -- the core of the 'cannot discriminate' argument
    rng = {}
    for nm, v in (("lnN", lnN), ("sqrt_lnN", np.sqrt(lnN)), ("lnN^(1/9)", lnN ** (1 / 9)),
                  ("lnlnN", np.log(lnN)), ("L", L)):
        rng[nm] = [float(v.min()), float(v.max()), float(v.max() / v.min())]
    out["coordinate_ranges_[min,max,ratio]"] = rng
    for nm, NN in (("N=1e12", 1e12), ("N=1e100", 1e100), ("N=1e10000", None)):
        lnx = math.log(NN) if NN else 10000 * math.log(10)
        out.setdefault("same_coordinates_far_away", {})[nm] = {
            "lnN": lnx, "sqrt_lnN": math.sqrt(lnx), "lnN^(1/9)": lnx ** (1 / 9), "lnlnN": math.log(lnx)}
    # collinearity of the candidate basis functions over the data
    basis = np.column_stack([np.sqrt(lnN), np.log(lnN), lnN ** (1 / 9), lnN, np.ones_like(lnN)])
    C = np.corrcoef(basis[:, :4].T)
    out["corr_[sqrt,loglog,ln^(1/9),ln]"] = [[round(float(x), 6) for x in row] for row in C]
    out["cond_number_[sqrt,loglog,1]"] = float(np.linalg.cond(design("A", lnN)[0]))
    # fits
    fits = {}
    cut = Ns.min() + 0.8 * (Ns.max() - Ns.min())
    tr = Ns <= cut
    te = Ns > cut
    for name in MODELS:
        entry = {}
        for label, idx in (("all", np.arange(len(Ns))), ("jumps", ji)):
            try:
                p, se, res, cond, pn = fit(name, lnN[idx], L[idx])
            except Exception as e:  # noqa
                entry[label] = {"error": str(e)}
                continue
            entry[label] = {"params": dict(zip(pn, p)), "se_ols": dict(zip(pn, se)),
                            "rms_resid": float(np.sqrt(np.mean(res ** 2))),
                            "max_abs_resid": float(np.max(np.abs(res))), "cond": cond}
        # out-of-sample: train on N<=cut, test on top 20%
        try:
            p, se, res, cond, pn = fit(name, lnN[tr], L[tr])
            pred = model_predict(name, p, lnN[te])
            err = L[te] - pred
            entry["oos_top20pct"] = {"train_N_max": float(Ns[tr].max()), "test_N": [float(Ns[te].min()), float(Ns[te].max())],
                                     "params_train": dict(zip(pn, p)),
                                     "rmse": float(np.sqrt(np.mean(err ** 2))), "bias": float(np.mean(err)),
                                     "max_abs": float(np.max(np.abs(err)))}
        except Exception as e:  # noqa
            entry["oos_top20pct"] = {"error": str(e)}
        # sensitivity to Nmin/Nmax
        sens = []
        for nmin in (5, 10, 20, 40, 60):
            for nmax in (100, int(0.75 * Nmax), Nmax):
                sel = (Ns >= nmin) & (Ns <= nmax)
                if sel.sum() < 8:
                    continue
                try:
                    p, se, res, cond, pn = fit(name, lnN[sel], L[sel])
                    sens.append({"Nmin": nmin, "Nmax": nmax, "params": dict(zip(pn, [round(x, 5) for x in p]))})
                except Exception:  # noqa
                    pass
        entry["sensitivity"] = sens
        # parameter spread across the sensitivity grid
        spread = {}
        for s in sens:
            for kk, vv in s["params"].items():
                spread.setdefault(kk, []).append(vv)
        entry["sensitivity_param_range"] = {kk: [min(v), max(v)] for kk, v in spread.items()}
        # extrapolation of the 'all' fit
        if "params" in entry.get("all", {}):
            pa = list(entry["all"]["params"].values())
            ex = {}
            for e10 in (3, 6, 12, 100, 1000, 10000):
                lnx = e10 * math.log(10)
                Lp = float(model_predict(name, pa, np.array([lnx]))[0]) if name not in ("B",) else float(pa[0] * lnx ** pa[1])
                ex["1e%d" % e10] = {"L_pred": Lp, "log10_r_pred": (lnx - Lp) / math.log(10)}
            entry["extrapolation_all_fit"] = ex
        fits[name] = entry
    out["fits"] = fits
    if include_table:
        rows = []
        for n in sorted(r):
            if n < 1:
                continue
            v = r[n]
            row = {"N": n, "r": v, "r_over_N": v / n}
            Lx = math.log(n / v)
            row["L"] = Lx
            if n >= 2:
                ln_ = math.log(n)
                row["L_over_sqrt_lnN"] = Lx / math.sqrt(ln_)
                row["L_over_lnN_1_9"] = Lx / ln_ ** (1 / 9)
                row["lnL_over_lnlnN"] = (math.log(Lx) / math.log(ln_)) if (Lx > 0 and ln_ > 1) else ""
            rows.append(row)
        with open(os.path.join(RES, "k%d_inductive_table.csv" % k), "w", newline="") as fh:
            w = csv.DictWriter(fh, fieldnames=["N", "r", "r_over_N", "L", "L_over_sqrt_lnN", "L_over_lnN_1_9", "lnL_over_lnlnN"])
            w.writeheader()
            w.writerows(rows)
    return out


def main():
    res = {}
    for k, fn in ((3, "b003002.txt"), (4, "b003003.txt"), (5, "b003004.txt")):
        r = read_bfile(os.path.join(OEIS, fn))
        r.pop(0, None)
        res[str(k)] = analyse(k, r, Nmin=10, include_table=True)
    # construction constraints on extrapolations (k=3): r(N) >= max(base3, Behrend)
    cons_path = os.path.join(RES, "constructions_large.csv")
    if os.path.exists(cons_path):
        cons = {}
        with open(cons_path) as fh:
            for row in csv.DictReader(fh):
                cons[float(row["log10N"])] = row
        checks = []
        for e10 in (3, 6, 12):
            row = cons.get(float(e10))
            if not row:
                continue
            lnx = e10 * math.log(10)
            Lmax = min(float(row["ln_N_over_base3"]), float(row["ln_N_over_behrend"]))
            for name, entry in res["3"]["fits"].items():
                Lp = entry.get("extrapolation_all_fit", {}).get("1e%d" % e10, {}).get("L_pred")
                if Lp is not None:
                    checks.append({"N": "1e%d" % e10, "model": name, "L_pred": Lp,
                                   "L_max_allowed_by_constructions": Lmax, "violates": Lp > Lmax})
        res["3"]["extrapolation_vs_constructions"] = checks
    with open(os.path.join(RES, "inductive_fits.json"), "w") as fh:
        json.dump(res, fh, indent=1)
    # compact console summary
    for k in ("3", "4", "5"):
        f = res[k]["fits"]
        print("k=%s range %s" % (k, res[k]["N_range"]))
        for name in MODELS:
            e = f[name]
            a = e.get("all", {})
            o = e.get("oos_top20pct", {})
            print("  %-3s params=%s rms=%.4f oos_rmse=%s" % (name, {kk: round(v, 4) for kk, v in a.get("params", {}).items()},
                                                          a.get("rms_resid", float("nan")), round(o.get("rmse", float("nan")), 4)))


if __name__ == "__main__":
    main()
