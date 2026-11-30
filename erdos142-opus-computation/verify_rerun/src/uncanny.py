"""uncanny.py -- the 'uncanny valley' between proven bounds at astronomically large N.

Everything is expressed through the deficit D(N) = ln(N / r) (natural log), so
N = 10^10000 never has to be formed.  mpmath (50 digits) is used throughout
(Gowers' constant 2^(-2^14) underflows IEEE doubles).

Lower bounds (constructions; a SMALLER deficit is a BIGGER set):
  k=3  Behrend form        D = 2 sqrt(2 ln2) sqrt(lnN)                    [o(1) dropped]
       O'Bryant/Elkin form  r >= 1.2535 (2 log2 N)^(1/4) N 4^(-sqrt(2 log2 N))
                            (explicit leading constant sqrt(360)/(e pi^1.5), 'sufficiently large N')
       EHPS 2024           r >= N 2^(-(C+o(1)) sqrt(log2 N)), C = 2 sqrt(log2(24/7))  [o(1) dropped]
       Behrend construction, actual size: exact digit DP (constructions.py) for N=10^10;
                            local-CLT estimate (calibrated against the exact DP) beyond.
  k=4  O'Bryant n=2        r >= C N 2^(-2 sqrt2 sqrt(log2 N) + (1/4) log2 log2 N), C unknown (C=1 used)
       inherited           r_4 >= r_3 >= EHPS
  k=5  O'Bryant n=3        r >= C N 2^(-6 (log2 N)^(1/3) + (1/6) log2 log2 N), C unknown (C=1 used)
       inherited           r_5 >= r_3 >= EHPS
Upper bounds (a BIGGER deficit is a stronger bound); constants are NOT explicit
unless stated, so each is tabulated for c in {0.01, 0.1, 1}:
  k=3  Roth-type   N/lnlnN            D = ln lnlnN
       Bloom-Sisask 2020  N/(lnN)^(1+c')   D = (1+c') lnlnN  (c'>0 tiny, tabulated at c'=0)
       Kelley-Meka 2023    D = c (lnN)^(1/12)
       Bloom-Sisask 2023   D = c (lnN)^(1/9)
       Raghavan 2026 (arXiv:2603.27045, abstract)  D = c (lnN)^(1/6) / lnlnN
       hypothetical shape  D = c (lnN)^(1/6)   (no attribution; 'if the loglog loss were removed')
  k=4  Green-Tao 2017  N/(lnN)^c   D = c lnlnN
       OpenAI manuscript 2026 (claimed, all k)  D = c (lnN)^eps, eps unknown -> eps in {0.01, 0.1}
  k=5  Gowers 2001  N (lnlnN)^(-c5), c5 = 2^(-2^(5+9))   D = c5 ln lnlnN   (explicit constant)
       Leng-Sah-Sawhney 2024  D = (lnlnN)^(c5'), c5' unknown -> {0.01, 0.1, 1}
       OpenAI manuscript 2026 (claimed)  D = c (lnN)^eps
Usage: py -3.12 -I src/uncanny.py
"""
import json
import os

import mpmath as mp

mp.mp.dps = 50
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RES = os.path.join(ROOT, "results")

LN2 = mp.log(2)
OB3 = mp.sqrt(360) / (mp.e * mp.pi ** mp.mpf(1.5))       # O'Bryant explicit r_3 constant
C_EHPS = 2 * mp.sqrt(mp.log(mp.mpf(24) / 7) / LN2)         # in base-2 normalisation


def behrend_clt_deficit(lnN):
    """ln(N / size) for Behrend's construction (digits < m, base 2m-1, best shell),
    local-CLT estimate of the best shell: (#digit vectors <= N-1)/sqrt(2 pi d Var(a^2)).
    Top digit handled by allowing a_{d-1} <= t (t+1 choices)."""
    best = None
    lnN = mp.mpf(lnN)
    # scan m = round(e^u / 2) on a grid of u = ln(2m) around the optimum
    u_opt = mp.sqrt((lnN + LN2) * LN2 / 2)
    seen = set()
    for i in range(1201):
        u = u_opt * (mp.mpf("0.5") + i * mp.mpf("1.5") / 1200)
        m = max(mp.mpf(2), mp.nint(mp.exp(u) / 2))
        key = mp.nstr(m, 30)
        if key in seen:
            continue
        seen.add(key)
        B = 2 * m - 1
        lnB = mp.log(B)
        # max element with d full digits is (m-1)(B^d-1)/(B-1) ~ B^d/2 ; d = floor((lnN+ln2)/lnB)
        d = int(mp.floor((lnN + LN2) / lnB))
        if d < 2:
            continue
        # top digit t: t*B^(d-1) + (B^(d-1)-1)/2 <= N-1 , t <= m-1
        room = mp.exp(lnN - (d - 1) * lnB)      # N / B^(d-1)
        t = min(m - 1, mp.floor(room - mp.mpf(1) / 2))
        if t < 0:
            d -= 1
            t = m - 1
        # Var(a^2), a uniform on {0..m-1}: closed forms of sum a^2, sum a^4
        s2 = (m - 1) * m * (2 * m - 1) / 6
        s4 = (m - 1) * m * (2 * m - 1) * (3 * (m - 1) ** 2 + 3 * (m - 1) - 1) / 30
        var = s4 / m - (s2 / m) ** 2
        ln_count = mp.log(t + 1) + (d - 1) * mp.log(m) - mp.log(mp.sqrt(2 * mp.pi * d * var))
        D = lnN - ln_count
        if best is None or D < best[0]:
            best = (D, m, d, t)
    return best


def count_digit_set(N, B, allowed):
    """exact #{0 <= x <= N-1 : every base-B digit of x lies in `allowed`} (Python ints)."""
    allowed = sorted(set(allowed))
    if N <= 0:
        return 0
    M = N - 1
    D = []
    while M:
        D.append(M % B)
        M //= B
    D = D[::-1] or [0]
    a = len(allowed)
    total, L = 0, len(D)
    for i, di in enumerate(D):
        rem = L - 1 - i
        total += sum(1 for c in allowed if c < di) * a ** rem
        if di not in allowed:
            return total
    return total + 1


def read_b(path):
    vals = {}
    with open(path) as fh:
        for line in fh:
            if line.strip():
                x, y = line.split()
                vals[int(x)] = int(y)
    return vals


def product_exponent_set(k):
    """best (M+1, r_k(M+1)) for the product construction (digit set in base 2M+1) from OEIS data."""
    fn = {3: "b003002.txt", 4: "b003003.txt", 5: "b003004.txt"}[k]
    b = read_b(os.path.join(ROOT, "data", "oeis", fn))
    best = max(((mp.log(v) / mp.log(2 * n - 1), n, v) for n, v in b.items() if n >= 2), key=lambda t: t[0])
    return best


def explicit_digit_deficit(k, e10):
    """deficit of the best simple explicit digit construction at N = 10^e10 (exact integer count)."""
    N = 10 ** e10
    lnN = e10 * mp.log(10)
    if k == 3:
        c = count_digit_set(N, 3, (0, 1))
        return lnN - mp.log(c), "base-3 digits {0,1} (exact count)"
    if k == 5:
        c = count_digit_set(N, 5, (0, 1, 2, 3))
        return lnN - mp.log(c), "base-5 digits {0,1,2,3} (prime-k construction, exact count)"
    # k = 4: product construction with an extremal 4-AP-free digit set D of [0,M], base B=2M+1;
    # every x with d full digits is <= (B^d-1)/2, so size >= |D|^d with d = floor(log_B(2N-1)).
    e, n1, v = product_exponent_set(4)
    B = 2 * (n1 - 1) + 1
    d = 0
    while (B ** (d + 1) - 1) // 2 <= N - 1:
        d += 1
    return lnN - d * mp.log(v), "product construction, D extremal in [0,%d] (|D|=%d, base %d, exponent %s)" % (n1 - 1, v, B, mp.nstr(e, 6))


def lower_bounds(k, lnN):
    log2N = lnN / LN2
    out = {}
    e10 = int(mp.nint(lnN / mp.log(10)))
    dd, label = explicit_digit_deficit(k, e10)
    out["explicit_digit_construction"] = dd
    out["_explicit_label"] = label
    if k == 3:
        out["Behrend_form_2sqrt(2ln2)"] = 2 * mp.sqrt(2 * LN2) * mp.sqrt(lnN)
        out["OBryant_Elkin_explicit"] = 2 * mp.sqrt(2 * LN2 * lnN) - mp.log(OB3) - mp.log(2 * log2N) / 4
        out["EHPS_2024_form"] = C_EHPS * mp.sqrt(log2N) * LN2
        out["Behrend_construction_CLT_estimate"] = behrend_clt_deficit(lnN)[0]
    elif k == 4:
        out["OBryant_n2_form_C=1"] = 2 * mp.sqrt(2) * mp.sqrt(log2N) * LN2 - mp.log(log2N) / 4
        out["inherited_EHPS_from_k3"] = C_EHPS * mp.sqrt(log2N) * LN2
    elif k == 5:
        out["OBryant_n3_form_C=1"] = 6 * log2N ** (mp.mpf(1) / 3) * LN2 - mp.log(log2N) / 6
        out["inherited_EHPS_from_k3"] = C_EHPS * mp.sqrt(log2N) * LN2
    return out


def upper_bounds(k, lnN):
    ll = mp.log(lnN)
    out = {}
    cs = (mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf(1))
    if k == 3:
        out["Roth_N/lnlnN_C=1"] = mp.log(ll)
        out["BloomSisask2020_N/(lnN)^(1+c'),c'->0"] = ll
        for c in cs:
            out["KelleyMeka_c=%s" % c] = c * lnN ** (mp.mpf(1) / 12)
            out["BloomSisask2023_c=%s" % c] = c * lnN ** (mp.mpf(1) / 9)
            out["Raghavan2026_c=%s" % c] = c * lnN ** (mp.mpf(1) / 6) / ll
            out["hypothetical_(lnN)^(1/6)_c=%s" % c] = c * lnN ** (mp.mpf(1) / 6)
    elif k == 4:
        for c in cs:
            out["GreenTao_c=%s" % c] = c * ll
        for e in (mp.mpf("0.01"), mp.mpf("0.1")):
            out["OpenAI2026_claim_c=1_eps=%s" % e] = lnN ** e
    elif k == 5:
        c5 = mp.mpf(2) ** (-(mp.mpf(2) ** 14))
        out["Gowers2001_explicit_c=2^-2^14"] = c5 * mp.log(ll)
        for c in cs:
            out["LengSahSawhney_exponent=%s" % c] = ll ** c
        for e in (mp.mpf("0.01"), mp.mpf("0.1")):
            out["OpenAI2026_claim_c=1_eps=%s" % e] = lnN ** e
    return out


def solve_x(f, x0):
    return mp.findroot(f, x0)


def main():
    Ns = {"1e10": 10, "1e100": 100, "1e1000": 1000, "1e10000": 10000}
    table = {}
    for k in (3, 4, 5):
        table[str(k)] = {}
        for lab, e in Ns.items():
            lnN = e * mp.log(10)
            lo = lower_bounds(k, lnN)
            explicit_label = lo.pop("_explicit_label")
            if k == 3 and e <= 18:
                # exact Behrend DP value from constructions_large.csv (log10N grid point)
                import csv
                cpath = os.path.join(RES, "constructions_large.csv")
                if os.path.exists(cpath):
                    with open(cpath) as fh:
                        for crow in csv.DictReader(fh):
                            if float(crow["log10N"]) == float(e):
                                lo["Behrend_construction_exact_DP"] = mp.mpf(crow["ln_N_over_behrend"])
            up = upper_bounds(k, lnN)
            best_lo_name = min(lo, key=lambda kk: lo[kk])
            # strongest upper bound for each constant scenario
            row = {"lnN": mp.nstr(lnN, 12),
                   "lower_bound_deficits": {kk: mp.nstr(v, 10) for kk, v in lo.items()},
                   "upper_bound_deficits": {kk: mp.nstr(v, 10) for kk, v in up.items()},
                   "explicit_digit_construction_is": explicit_label,
                   "best_lower": best_lo_name}
            gaps = {}
            for kk, v in up.items():
                g = lo[best_lo_name] - v
                gaps[kk] = {"gap_nats": mp.nstr(g, 10), "gap_decimal_digits": mp.nstr(g / mp.log(10), 8),
                            "upper_over_lower_ratio_log10": mp.nstr(g / mp.log(10), 8)}
            row["gap_best_lower_minus_each_upper"] = gaps
            # headline: strongest non-claimed upper bound with every unknown constant set to 1
            cand = {kk: v for kk, v in up.items()
                    if "OpenAI" not in kk and "hypothetical" not in kk
                    and ("c=" not in kk or "c=1.0" in kk or "Gowers" in kk)
                    and ("exponent=" not in kk or "exponent=1.0" in kk)}
            bu = max(cand, key=lambda kk: cand[kk])
            g = lo[best_lo_name] - cand[bu]
            row["headline_gap"] = {"best_lower": best_lo_name, "best_lower_deficit": mp.nstr(lo[best_lo_name], 10),
                                   "best_upper_constants_1": bu, "best_upper_deficit": mp.nstr(cand[bu], 10),
                                   "gap_nats": mp.nstr(g, 8), "gap_log10_factor": mp.nstr(g / mp.log(10), 8)}
            table[str(k)][lab] = row
    # crossovers
    cross = {}
    for c in (mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf(1)):
        # x = ln ln N; Bloom-Sisask-2023 c e^{x/9} = x  (beats N/lnN-type bound with c'=0)
        f = lambda x: c * mp.exp(x / 9) - x  # noqa: E731
        x = solve_x(f, 9 * mp.log(9 / c) + 30)
        cross["BS2023_beats_(lnN)^-1_c=%s" % c] = {"lnlnN": mp.nstr(x, 8), "log10_log10_N": mp.nstr((x - mp.log(mp.log(10))) / mp.log(10), 8)}
        f = lambda x: c * mp.exp(x / 12) - x  # noqa: E731
        x = solve_x(f, 12 * mp.log(12 / c) + 40)
        cross["KM2023_beats_(lnN)^-1_c=%s" % c] = {"lnlnN": mp.nstr(x, 8), "log10_log10_N": mp.nstr((x - mp.log(mp.log(10))) / mp.log(10), 8)}
        # Kelley-Meka with constant c proves r < N/2 only when c (lnN)^(1/12) > ln 2
        lnN_half = (LN2 / c) ** 12
        cross["KM2023_proves_r<N/2_c=%s" % c] = {"lnN": mp.nstr(lnN_half, 8), "log10_N": mp.nstr(lnN_half / mp.log(10), 8)}
    # Raghavan vs Bloom-Sisask (same c): (lnN)^(1/18) = lnlnN
    f = lambda x: mp.exp(x / 18) - x  # noqa: E731
    x = solve_x(f, 80)
    cross["Raghavan_beats_BS2023_same_c"] = {"lnlnN": mp.nstr(x, 8), "log10_log10_N": mp.nstr((x - mp.log(mp.log(10))) / mp.log(10), 8)}
    # O'Bryant k=5 vs inherited EHPS: 6 ln2 y^(1/3) = C_EHPS ln2 y^(1/2), y = log2 N
    y = (6 / C_EHPS) ** 6
    cross["OBryant_k5_beats_inherited_EHPS_(leading_terms)"] = {"log2N": mp.nstr(y, 8), "log10_N": mp.nstr(y * LN2 / mp.log(10), 8)}
    # EHPS vs Behrend leading constants
    cross["EHPS_constant_natural_log"] = mp.nstr(C_EHPS * mp.sqrt(LN2), 10)
    cross["Behrend_constant_natural_log"] = mp.nstr(2 * mp.sqrt(2 * LN2), 10)
    cross["Gowers_c5_log10"] = mp.nstr(-(mp.mpf(2) ** 14) * LN2 / mp.log(10), 10)
    # calibration of the Behrend CLT estimate against exact DP values (constructions_large.csv)
    calib = []
    path = os.path.join(RES, "constructions_large.csv")
    if os.path.exists(path):
        import csv
        with open(path) as fh:
            for row in csv.DictReader(fh):
                l10 = float(row["log10N"])
                if l10 in (6.0, 9.0, 12.0, 15.0, 18.0):
                    lnN = mp.log(int(row["N"]))
                    est = behrend_clt_deficit(lnN)
                    calib.append({"log10N": l10, "exact_deficit": float(row["ln_N_over_behrend"]),
                                  "clt_deficit": float(est[0]), "clt_m": est[1], "clt_d": est[2]})
    out = {"table": table, "crossovers": cross, "behrend_clt_calibration": calib}
    with open(os.path.join(RES, "uncanny_bounds.json"), "w") as fh:
        json.dump(out, fh, indent=1, default=str)
    # flat CSV for the main table
    import csv
    with open(os.path.join(RES, "uncanny_bounds.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["k", "N", "side", "bound", "deficit_ln(N/r)", "log10(N/r)"])
        for k, rows in table.items():
            for lab, row in rows.items():
                for side, key in (("lower(construction)", "lower_bound_deficits"), ("upper", "upper_bound_deficits")):
                    for name, v in row[key].items():
                        w.writerow([k, lab, side, name, v, mp.nstr(mp.mpf(v) / mp.log(10), 8)])
    print(json.dumps(out, indent=1, default=str)[:6000])


if __name__ == "__main__":
    main()
