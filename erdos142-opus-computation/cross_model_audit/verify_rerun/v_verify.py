"""Independent reproducibility verifier for C2_cross_model_audit.md (written 2026-11-29
from scratch; shares no code with the audited scripts or with the C2 auditor's scripts).

Methods (deliberately different from the audited ones):
  * AP-free families are built by a vectorised numpy "column append" construction
    (all subsets of {0..n-1} with no k-AP), not by DFS.
  * R_{k,D}(n) is a forward max-plus DP over the window graph whose vertices are the
    AP-free masks of [W] and whose edges are the AP-free masks of [W+1]; a SHA-256
    repeat of the normalised vector is re-confirmed by an exact array comparison.
  * Half-extension rows are recomputed by pairing ALL AP-free left halves with ALL
    AP-free right halves (vectorised crossing-AP test), not by a search.
  * D = 19 periodic maxima are computed by integer linear programming (HiGHS via
    scipy.optimize.milp), not by branch and bound.
Usage: py -3.12 -I -B v_verify.py {enum|density|half|sandwich|p19|cores|orbits}
"""
import hashlib
import json
import os
import re
import sys
import time
from collections import Counter
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
AUDIT = os.path.dirname(HERE)
OEIS = os.path.join(AUDIT, 'oeis_downloads')
NOTES = os.path.join(os.path.dirname(os.path.dirname(AUDIT)), 'research_notes',
                     'Erdős 142 Opus research dossier', 'C2_cross_model_audit.md')
U1 = np.uint64(1)


def out_json(name, obj):
    with open(os.path.join(HERE, name), 'w', encoding='utf-8') as f:
        json.dump(obj, f, indent=1, default=str)


def load_bfile(name):
    d = {}
    with open(os.path.join(OEIS, name), encoding='utf-8') as f:
        for line in f:
            if line.startswith('#'):
                continue
            s = line.split()
            if len(s) >= 2 and s[0].isdigit():
                d[int(s[0])] = int(s[1])
    return d


def apfree(k, n, steps=None):
    """Sorted uint64 array of all subsets of {0..n-1} with no k-term AP whose
    difference is in `steps` (None = any positive difference); sizes[i] = number of
    such subsets of {0..i-1} (they are exactly the first sizes[i] entries)."""
    A = np.zeros(1, dtype=np.uint64)
    sizes = [1]
    for x in range(n):
        ok = np.ones(A.shape[0], dtype=bool)
        if steps is None:
            ds = range(1, x // (k - 1) + 1)
        else:
            ds = [d for d in steps if (k - 1) * d <= x]
        for d in ds:
            M = 0
            for j in range(1, k):
                M |= 1 << (x - j * d)
            M = np.uint64(M)
            ok &= (A & M) != M
        A = np.concatenate([A, A[ok] | np.uint64(1 << x)])
        sizes.append(int(A.shape[0]))
    return A, sizes


def has_kap(S, k):
    S = set(S)
    for a in S:
        for b in S:
            if b > a:
                d = b - a
                if all(a + j * d in S for j in range(k)):
                    return True
    return False


# ----------------------------------------------------------------------------- enum
def task_enum():
    t0 = time.time()
    res = {}
    b = {3: load_bfile('b003002.txt'), 4: load_bfile('b003003.txt'), 5: load_bfile('b003004.txt')}
    cnt = {3: load_bfile('b051013.txt'), 4: load_bfile('b066369.txt')}
    a262347 = load_bfile('b262347.txt')
    k5_notes = [1, 2, 4, 8, 16, 31, 61, 120, 236, 456, 880, 1716, 3345, 6389, 12221, 23367,
                45132, 85903, 163391, 310713, 590631, 1106528]
    for k, n in ((3, 28), (4, 22), (5, 22)):
        A, sizes = apfree(k, n)
        pc = np.bitwise_count(A).astype(np.int64)
        r, nmax = [], []
        for i in range(n + 1):
            sub = pc[:sizes[i]]
            m = int(sub.max())
            r.append(m)
            nmax.append(int((sub == m).sum()))
        row = {'n_max': n, 'I_k': sizes, 'r_k': r, 'count_max_sets': nmax}
        row['r_vs_bfile_mismatch'] = [i for i in range(1, n + 1) if b[k].get(i) != r[i]]
        if k in cnt:
            row['I_vs_bfile_mismatch'] = [i for i in range(n + 1) if cnt[k].get(i) != sizes[i]]
        else:
            row['I_vs_notes_k5_list_mismatch'] = [i for i in range(len(k5_notes)) if k5_notes[i] != sizes[i]]
        if k == 3:
            row['A262347_mismatch'] = [i for i in range(n + 1) if a262347.get(i) != nmax[i]]
        res[k] = row
        print(k, 'done', {x: y for x, y in row.items() if 'mismatch' in x}, round(time.time() - t0, 1), flush=True)
    res['bfile_ranges'] = {f: [min(load_bfile(f)), max(load_bfile(f))] for f in os.listdir(OEIS)}
    b3 = b[3]
    res['r3_210'] = b3.get(210)
    res['r3_211'] = b3.get(211)
    res['A051013_38_39'] = [cnt[3].get(38), cnt[3].get(39)]
    res['seconds'] = round(time.time() - t0, 1)
    out_json('v_enum.json', res)
    print(json.dumps({x: y for x, y in res.items() if x not in (3, 4, 5)}, indent=1))


# -------------------------------------------------------------------------- density
def window_graph(k, steps, Amask=None):
    smax = max(steps)
    W = (k - 1) * smax
    L = W + 1
    if Amask is None:
        std = list(steps) == list(range(1, smax + 1))
        Amask, _ = apfree(k, L, None if std else list(steps))
    mL = Amask[Amask < np.uint64(1 << L)]
    verts = mL[mL < np.uint64(1 << W)]
    V, E = int(verts.size), int(mL.size)
    u0 = verts >> U1
    p0 = np.searchsorted(verts, u0)
    assert np.all(verts[p0] == u0)
    x1 = verts | np.uint64(1 << W)
    q = np.minimum(np.searchsorted(mL, x1), E - 1)
    has1 = mL[q] == x1
    u1 = u0 | np.uint64(1 << (W - 1))
    p1 = np.minimum(np.searchsorted(verts, u1), V - 1)
    assert np.all(verts[p1][has1] == u1[has1])
    assert V + int(has1.sum()) == E
    p1 = np.where(has1, p1, 0)
    w = (verts & U1).astype(np.int64)
    assert verts[0] == 0
    return dict(W=W, L=L, V=V, E=E, p0=p0, p1=p1, has1=has1, w=w)


NEG = np.int64(-10 ** 15)


def step(F, g):
    a = F[g['p0']]
    b = np.where(g['has1'], F[g['p1']], NEG)
    return np.maximum(np.maximum(a, b) + g['w'], NEG)


def run_dp(g, maxn=40000):
    F = np.full(g['V'], NEG, dtype=np.int64)
    F[0] = 0
    R = [0]
    seen = {}
    for n in range(1, maxn + 1):
        F = step(F, g)
        mx = int(F.max())
        R.append(mx)
        if n > g['W']:
            key = hashlib.sha256((F - mx).tobytes()).digest()
            if key in seen:
                return R, seen[key], n
            seen[key] = n
    raise RuntimeError('no repeat')


def confirm_repeat(g, s, t):
    F = np.full(g['V'], NEG, dtype=np.int64)
    F[0] = 0
    Gs = None
    for n in range(1, t + 1):
        F = step(F, g)
        if n == s:
            Gs = F - F.max()
    return bool(np.array_equal(Gs, F - F.max()))


def analyse_sequence(R, s, t):
    T = t - s
    c = R[t] - R[s]
    lam = Fraction(c, T)
    p, q = lam.numerator, lam.denominator
    N = s + 6 * T + 600
    RR = list(R)
    while len(RR) <= N:
        RR.append(RR[len(RR) - T] + c)
    g = [q * RR[n] - p * n for n in range(len(RR))]
    P = None
    for cand in range(1, T + 1):
        if T % cand == 0 and all(g[n + cand] == g[n] for n in range(s, s + T)):
            P = cand
            break
    fails = [n for n in range(0, s) if g[n + P] != g[n]]
    n0 = (max(fails) + 1) if fails else 0
    window = g[:s + T]
    Cstar = max(window)
    att = [n for n in range(len(g)) if g[n] == Cstar]
    return dict(delta=str(lam), T=T, s=s, quasi_period=P, n0=n0, n_fail_before_n0=len(fails),
                Cstar=Cstar, Cstar_attained=att, R=RR)


def task_density():
    t0 = time.time()
    cases = [(3, D) for D in range(1, 14)] + [(4, D) for D in range(1, 7)] + [(5, D) for D in range(1, 6)]
    Lmax = {3: 27, 4: 19, 5: 21}
    fam = {k: apfree(k, Lmax[k])[0] for k in Lmax}
    codex = json.load(open(os.path.join(AUDIT, 'copies', 'codex_verify', 'certificates.json')))
    cmap = {(c['k'], c['cutoff']): c for c in codex}
    sp = json.load(open(os.path.join(AUDIT, 'results_sandwich_prefix.json'), encoding='utf-8'))
    spmap = {(r['k'], r['D']): r for r in sp['rows']}
    idd = json.load(open(os.path.join(AUDIT, 'results_independent_density.json'), encoding='utf-8'))
    idmap = {(r['k'], r['D']): r for r in idd}
    bf = {3: load_bfile('b003002.txt'), 4: load_bfile('b003003.txt'), 5: load_bfile('b003004.txt')}
    rows = []
    for k, D in cases:
        t1 = time.time()
        g = window_graph(k, list(range(1, D + 1)), fam[k])
        R, s, t = run_dp(g)
        exact = confirm_repeat(g, s, t)
        a = analyse_sequence(R, s, t)
        c = cmap[(k, D)]
        spr = spmap[(k, D)]
        row = dict(k=k, D=D, V=g['V'], E=g['E'], repeat_confirmed_exactly=exact, delta=a['delta'],
                   quasi_period=a['quasi_period'], n0=a['n0'], n_fail=a['n_fail_before_n0'],
                   Cstar=a['Cstar'], Cstar_attained_first=a['Cstar_attained'][:6],
                   vector_period=a['T'], repeat_start=a['s'],
                   R_eq_bfile_upto_L=all(R[n] == bf[k][n] for n in range(1, g['L'] + 1)),
                   codex_density_match=(c['density'] == a['delta']),
                   codex_VE_match=(c['vertices'] == g['V'] and c['edges'] == g['E']),
                   codex_C_match=(c['prefix_excess_numerator'] == a['Cstar']),
                   c2_json_match=dict(delta=spr['delta'] == a['delta'], C=spr['C_star_exact_optimal'] == a['Cstar'],
                                      P=spr['quasi_period'] == a['quasi_period'], n0=spr['quasi_transient_n0'] == a['n0'],
                                      Catt=spr['C_star_attained_at_n'] == a['Cstar_attained'][:len(spr['C_star_attained_at_n'])]),
                   howard_match=idmap[(k, D)]['density_howard'] == a['delta'],
                   seconds=round(time.time() - t1, 2))
        if (k, D) == (3, 12):
            RR = a['R']
            row['R_360'] = RR[360]
            row['R_537'] = RR[537]
            row['fails_P177_below_361'] = sum(1 for n in range(361) if RR[n + 177] != RR[n] + 56)
            row['max_fail_n'] = max(n for n in range(361) if RR[n + 177] != RR[n] + 56)
        row['R_first'] = a['R'][:30]
        rows.append(row)
        print({x: y for x, y in row.items() if x != 'R_first'}, flush=True)
    out_json('v_density.json', rows)
    print('total seconds', round(time.time() - t0, 1))


# ----------------------------------------------------------------------------- half
def crossing(k, m):
    CLs, CRs = [], []
    for d in range(1, (2 * m - 1) // (k - 1) + 1):
        for a0 in range(0, 2 * m - (k - 1) * d):
            pos = [a0 + j * d for j in range(k)]
            l = sum(1 << p for p in pos if p < m)
            r = sum(1 << (p - m) for p in pos if p >= m)
            if l and r:
                CLs.append(l)
                CRs.append(r)
    return np.array(CLs, dtype=np.uint64), np.array(CRs, dtype=np.uint64)


def compat(L, Rarr, CL, CR):
    Lm = np.uint64(L)
    rel = np.unique(CR[(CL & Lm) == CL])
    if rel.size == 0 or Rarr.size == 0:
        return np.ones(Rarr.size, dtype=bool)
    bad = ((Rarr[:, None] & rel[None, :]) == rel[None, :]).any(axis=1)
    return ~bad


def tomask_list(mask, offset=0):
    return [i + 1 + offset for i in range(64) if (mask >> i) & 1]


def task_half():
    t0 = time.time()
    codex = json.load(open(os.path.join(AUDIT, 'copies', 'half_extension_run', 'half_extension.json')))
    c2 = json.load(open(os.path.join(AUDIT, 'results_half_extension_independent.json'), encoding='utf-8'))
    c2map = {(r['k'], r['m']): r for r in c2}
    fam = {3: apfree(3, 20), 4: apfree(4, 16), 5: apfree(5, 14)}
    rows = []
    for c in codex:
        k, m = c['k'], c['m']
        t1 = time.time()
        A, sizes = fam[k]
        halves = A[:sizes[m]]
        pc = np.bitwise_count(halves).astype(np.int64)
        rm = int(pc.max())
        CL, CR = crossing(k, m)
        maxL = halves[pc == rm]
        hist = Counter()
        for L in maxL:
            comp = compat(int(L), halves, CL, CR)
            hist[rm + int(pc[comp].max())] += 1
        by = {s: halves[pc == s] for s in range(rm + 1)}
        T = 2 * rm
        while True:
            dist = {}
            for s in range(max(0, T - rm), min(rm, T) + 1):
                Ls, Rs = by[s], by[T - s]
                if Ls.size == 0 or Rs.size == 0:
                    continue
                cnt = 0
                for L in Ls:
                    cnt += int(compat(int(L), Rs, CL, CR).sum())
                if cnt:
                    dist[s] = cnt
            if dist:
                break
            T -= 1
        r2m = T
        best, worst = max(hist), min(hist)
        row = dict(k=k, m=m, r_m=rm, r_2m=r2m, Delta=2 * rm - r2m, optimal_left_count=int(maxL.size),
                   completion_histogram={str(x): hist[x] for x in sorted(hist)}, PoC=r2m - best,
                   worst_loss=r2m - worst, global_optima=sum(dist.values()),
                   left_sizes={str(x): dist[x] for x in sorted(dist)},
                   reflection_symmetric=all(dist.get(x) == dist.get(r2m - x) for x in dist))
        # comparisons
        row['codex_match'] = (c['half_optimum'] == rm and c['full_optimum'] == r2m and
                              c['optimal_left_count'] == row['optimal_left_count'] and
                              {str(a): b for a, b in c['completion_histogram'].items()} == row['completion_histogram'])
        fw = c['full_witness']
        row['codex_full_witness_ok'] = (not has_kap(fw, k)) and len(fw) == r2m and max(fw) <= 2 * m and min(fw) >= 1
        wok = True
        for tot, wv in c['witness_per_total'].items():
            left, full = wv['left'], wv['full']
            wok &= (not has_kap(full, k)) and len(full) == int(tot) and len(left) == rm and \
                set(left) == {x for x in full if x <= m} and not has_kap(left, k)
        row['codex_witnesses_ok'] = bool(wok)
        r2 = c2map[(k, m)]
        row['c2_match'] = (r2['global_optimum_count'] == row['global_optima'] and
                           {str(a): b for a, b in r2['global_optimum_left_size_distribution'].items()} == row['left_sizes'] and
                           r2['price_of_commitment'] == row['PoC'] and r2['worst_commitment_loss'] == row['worst_loss'])
        row['seconds'] = round(time.time() - t1, 2)
        rows.append(row)
        print(row, flush=True)
    # (3,14) specifics
    A, sizes = fam[3]
    h14 = A[:sizes[14]]
    pc14 = np.bitwise_count(h14)
    L14 = [int(x) for x in h14[pc14 == pc14.max()]]
    CL, CR = crossing(3, 14)
    comp = compat(L14[0], h14, CL, CR)
    bestR = [int(x) for x in h14[comp][np.bitwise_count(h14[comp]) == np.bitwise_count(h14[comp]).max()]]
    extra = dict(unique_left_14=[tomask_list(x) for x in L14],
                 best_right_completions_14=[tomask_list(x, 14) for x in bestR],
                 set11_is_apfree=not has_kap([1, 2, 4, 8, 9, 11, 19, 22, 23, 26, 28], 3),
                 set11_left_count=sum(1 for x in [1, 2, 4, 8, 9, 11, 19, 22, 23, 26, 28] if x <= 14))
    poc_pos = [(r['k'], r['m']) for r in rows if r['PoC'] > 0]
    extra['PoC_positive_rows'] = poc_pos
    extra['PoC_le_Delta_all'] = all(r['PoC'] <= r['Delta'] for r in rows)
    extra['PoC_eq_Delta_rows'] = [(r['k'], r['m']) for r in rows if r['PoC'] == r['Delta']]
    extra['PoC_eq_Delta_rows_with_PoC_pos'] = [(r['k'], r['m']) for r in rows if r['PoC'] == r['Delta'] and r['PoC'] > 0]
    extra['s_star'] = {f"{r['k']},{r['m']}": r['r_m'] - max(int(x) for x in r['left_sizes']) for r in rows
                       if r['r_m'] - max(int(x) for x in r['left_sizes']) > 0}
    extra['all_codex_match'] = all(r['codex_match'] for r in rows)
    extra['all_c2_match'] = all(r['c2_match'] for r in rows)
    extra['seconds'] = round(time.time() - t0, 1)
    out_json('v_half.json', {'rows': rows, 'extra': extra})
    print(json.dumps(extra, indent=1))


# ------------------------------------------------------------------------- sandwich
def task_sandwich():
    dens = json.load(open(os.path.join(HERE, 'v_density.json'), encoding='utf-8'))
    dmap = {(r['k'], r['D']): Fraction(r['delta']) for r in dens}
    bf = {3: load_bfile('b003002.txt'), 4: load_bfile('b003003.txt'), 5: load_bfile('b003004.txt'),
          6: load_bfile('b003005.txt')}
    rows = []
    for (k, D), delta in sorted(dmap.items()):
        r = bf[k]
        L = (k - 1) * D + 1
        Uone = Fraction(r[L], L)
        U2 = min(Fraction(r[n], n) for n in range(1, L + 1))
        U2_at = [n for n in range(1, L + 1) if Fraction(r[n], n) == U2]
        Nmax = max(r)
        Lpad = max(Fraction(r[m], m + D) for m in range(1, Nmax + 1))
        Lpad_at = [m for m in range(1, Nmax + 1) if Fraction(r[m], m + D) == Lpad]
        cyc = {N: Fraction(r[N], max(2 * N - 1, D + 1)) for N in range(1, D + 2)}
        LcycD1 = max(cyc.values())
        LcycD1_at = [N for N in cyc if cyc[N] == LcycD1]
        LcycD = max(cyc[N] for N in range(1, D + 1))
        LcycD_at = [N for N in range(1, D + 1) if cyc[N] == LcycD]
        Lbest = max(Lpad, LcycD1)
        rows.append(dict(k=k, D=D, L=L, delta=str(delta), U1=str(Uone), U2=str(U2), U2_at=U2_at,
                         Lpad=str(Lpad), Lpad_at=Lpad_at, Lcyc_N_le_D=str(LcycD), Lcyc_N_le_D_at=LcycD_at,
                         Lcyc_N_le_Dplus1=str(LcycD1), Lcyc_N_le_Dplus1_at=LcycD1_at,
                         sandwich_ok=(Lbest <= delta <= U2 <= Uone), U2_exact=(U2 == delta),
                         U2_lt_U1=(U2 < Uone), Lbest_exact=(Lbest == delta),
                         Lbest_with_N_le_D_exact=(max(Lpad, LcycD) == delta),
                         cyc_gt_pad_N_le_D=(LcycD > Lpad), cyc_gt_pad_N_le_Dplus1=(LcycD1 > Lpad),
                         ratio=str(U2 / Lbest), one_plus_D_over_L_lt_k_over_km1=(1 + Fraction(D, L) < Fraction(k, k - 1))))
    summ = dict(sandwich_all=all(x['sandwich_ok'] for x in rows), U2_exact=sum(x['U2_exact'] for x in rows),
                U2_lt_U1=sum(x['U2_lt_U1'] for x in rows), Lbest_exact=sum(x['Lbest_exact'] for x in rows),
                Lbest_N_le_D_exact=sum(x['Lbest_with_N_le_D_exact'] for x in rows),
                cyc_gt_pad_N_le_D=sum(x['cyc_gt_pad_N_le_D'] for x in rows),
                cyc_gt_pad_N_le_Dplus1=sum(x['cyc_gt_pad_N_le_Dplus1'] for x in rows),
                max_ratio=max((Fraction(x['ratio']), x['k'], x['D']) for x in rows),
                Lcyc_differs_when_N_eq_Dplus1_included=[(x['k'], x['D'], x['Lcyc_N_le_D'], x['Lcyc_N_le_Dplus1'])
                                                        for x in rows if x['Lcyc_N_le_D'] != x['Lcyc_N_le_Dplus1']])
    # Corollary B transfer checks
    tr = []
    for k in (3, 4, 5):
        for N in range(2, 200):
            Dn = -(-(N - 1) // (k - 1))
            if (k, Dn) not in dmap:
                continue
            dl = dmap[(k, Dn)]
            f = Fraction(bf[k][N], N)
            ok = dl <= f <= (1 + Fraction(Dn, N)) * dl <= (Fraction(k, k - 1) + Fraction(1, N)) * dl
            ok2 = all(f <= (1 + Fraction(D2, N)) * dmap[(k, D2)] for (kk, D2) in dmap if kk == k)
            tr.append((k, N, Dn, ok, ok2))
    summ['transfer_pairs'] = len(tr)
    summ['transfer_all_ok'] = all(t[3] and t[4] for t in tr)
    # doubling defects
    dd = {}
    for k in (3, 4, 5, 6):
        r = bf[k]
        top = max(r) // 2
        Dl = {m: 2 * r[m] - r[2 * m] for m in range(1, top + 1)}
        lo = top // 2
        dd[k] = dict(top=top, le1=[m for m in Dl if Dl[m] <= 1],
                     mean_rel=float(sum(Fraction(Dl[m], r[m]) for m in range(lo, top + 1)) / (top - lo + 1)),
                     mean_range=[lo, top], min_Delta=min(Dl.values()), negative=[m for m in Dl if Dl[m] < 0])
    summ['doubling'] = dd
    out_json('v_sandwich.json', {'rows': rows, 'summary': summ})
    for x in rows:
        print(x)
    print(json.dumps(summ, indent=1, default=str))


# ------------------------------------------------------------------------------ p19
def max_periodic_milp(p, D, k=3):
    from scipy.optimize import milp, LinearConstraint, Bounds
    edges = set()
    for d in range(1, D + 1):
        for x in range(p):
            e = frozenset((x + j * d) % p for j in range(k))
            edges.add(e)
    if any(len(e) == 1 for e in edges):
        return 0, None
    rows = []
    ub = []
    for e in edges:
        v = np.zeros(p)
        for i in e:
            v[i] = 1
        rows.append(v)
        ub.append(len(e) - 1)
    Aub = np.array(rows)
    c = -np.ones(p)
    cons = [LinearConstraint(Aub, -np.inf, np.array(ub, dtype=float))]
    # symmetry breaking: position 0 occupied (rotation)
    lb = np.zeros(p)
    lb[0] = 1
    opts = {'mip_rel_gap': 0.0}
    res = milp(c, constraints=cons, integrality=np.ones(p), bounds=Bounds(lb, np.ones(p)), options=opts)
    assert res.status == 0, res.message
    x = np.round(res.x).astype(int)
    word = ''.join(map(str, x))
    # independent re-check of the returned word
    for d in range(1, D + 1):
        for s0 in range(p):
            assert not all(x[(s0 + j * d) % p] for j in range(k))
    best = int(x.sum())
    # optimality proof by a second solve: sum >= best+1 must be infeasible
    cons2 = cons + [LinearConstraint(np.ones((1, p)), best + 1, np.inf)]
    res2 = milp(c, constraints=cons2, integrality=np.ones(p), bounds=Bounds(lb, np.ones(p)), options=opts)
    assert res2.status == 2, ('expected infeasible', res2.status, res2.message)
    return best, word


def task_p19():
    t0 = time.time()
    out = {}
    for p in range(20, 41):
        t1 = time.time()
        best, word = max_periodic_milp(p, 19)
        out[p] = dict(max=best, word=word, sec=round(time.time() - t1, 2))
        print(p, out[p], flush=True)
    codex = [5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 8, 10, 8, 10, 11]
    summ = dict(maxima=[out[p]['max'] for p in range(20, 41)],
                match_codex=[out[p]['max'] for p in range(20, 41)] == codex,
                best=str(max(Fraction(out[p]['max'], p) for p in range(20, 41))))
    # the ternary witness
    C = [x for x in range(27) if all(((x // 3 ** i) % 3) < 2 for i in range(3))]
    w = [1 if x in C else 0 for x in range(27)]
    summ['ternary_set'] = C
    summ['ternary_avoids_all_d_not_0_mod_27'] = all(not (w[x % 27] and w[(x + d) % 27] and w[(x + 2 * d) % 27])
                                                    for d in range(1, 200) if d % 27 for x in range(27))
    summ['ternary_fails_some_d_eq_0_mod_27'] = any(w[x] for x in range(27))
    summ['875/2774_vs_8/27_vs_6/19'] = [float(Fraction(875, 2774)), float(Fraction(8, 27)), float(Fraction(6, 19))]
    summ['seconds'] = round(time.time() - t0, 1)
    out_json('v_p19.json', {'periods': out, 'summary': summ})
    print(json.dumps(summ, indent=1))


# ---------------------------------------------------------------------------- cores
def task_cores():
    t0 = time.time()
    c2 = json.load(open(os.path.join(AUDIT, 'results_constraint_cores_independent.json'), encoding='utf-8'))
    c2map = {tuple(r['steps']): r['density'] for r in c2['rows']}
    res = {}
    for mask in range(256):
        S = [d for d in range(1, 9) if (mask >> (d - 1)) & 1]
        if not S:
            res[()] = '1'
            continue
        g = window_graph(3, S)
        R, s, t = run_dp(g)
        res[tuple(S)] = str(Fraction(R[t] - R[s], t - s))
    four9 = Fraction(4, 9)
    cnt = Counter(res.values())
    summ = dict(eq=sum(1 for v in res.values() if Fraction(v) == four9),
                above=sum(1 for v in res.values() if Fraction(v) > four9),
                below=sum(1 for v in res.values() if Fraction(v) < four9),
                top_densities=cnt.most_common(8),
                mismatches_vs_c2=[list(S) for S in res if c2map.get(S) != res[S]],
                seconds=round(time.time() - t0, 1))
    # Codex frontier: density 4/9 iff S contains a minimal upper-bound family;
    # density > 4/9 iff S is contained in a maximal higher-density family.
    cc = json.load(open(os.path.join(AUDIT, 'copies', 'codex_verify', 'constraint_cores.json')))
    mins = [set(x['steps']) for x in cc['minimal_upper_bound_families']]
    maxs = [set(x['steps']) for x in cc['maximal_higher_density_families']]
    summ['codex_n_minimal'] = len(mins)
    summ['codex_n_maximal'] = len(maxs)
    summ['codex_eq_predicate_disagreements'] = [list(S) for S in res if any(mn <= set(S) for mn in mins) != (Fraction(res[S]) == four9)]
    summ['codex_gt_predicate_disagreements'] = [list(S) for S in res if any(set(S) <= mx for mx in maxs) != (Fraction(res[S]) > four9)]
    wbad = []
    for x in cc['maximal_higher_density_families']:
        w = [int(ch) for ch in x['periodic_word']]
        p = len(w)
        ok = all(not (w[s0] and w[(s0 + d) % p] and w[(s0 + 2 * d) % p]) for d in x['steps'] for s0 in range(p))
        if not ok or Fraction(sum(w), p) <= four9 or Fraction(sum(w), p) != Fraction(res[tuple(sorted(x['steps']))]):
            wbad.append((x['steps'], x['periodic_word'], ok, str(Fraction(sum(w), p)), res[tuple(sorted(x['steps']))]))
    summ['codex_maximal_family_words_not_optimal_or_invalid'] = wbad
    summ['codex_minimal_family_densities_ok'] = all(x['certificate']['density'] == res[tuple(sorted(x['steps']))]
                                                    for x in cc['minimal_upper_bound_families'])
    out_json('v_cores.json', {'densities': {','.join(map(str, S)): v for S, v in res.items()}, 'summary': summ})
    print(json.dumps(summ, indent=1, default=str))


# --------------------------------------------------------------------------- orbits
def task_orbits():
    """Optimal periodic orbits from the tight subgraph of the potential
    h(v) = max_{0<=j<T} (q F_{s+j}(v) - j p) built from the DP (no Howard)."""
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    t0 = time.time()
    want = [(3, 3), (3, 4), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (4, 2), (4, 3), (5, 5)]
    Lmax = {3: 27, 4: 19, 5: 21}
    fam = {k: apfree(k, Lmax[k])[0] for k in Lmax}
    out = {}
    for k, D in want:
        g = window_graph(k, list(range(1, D + 1)), fam[k])
        R, s, t = run_dp(g)
        T = t - s
        lam = Fraction(R[t] - R[s], T)
        p, q = lam.numerator, lam.denominator
        F = np.full(g['V'], NEG, dtype=np.int64)
        F[0] = 0
        H = np.full(g['V'], NEG, dtype=np.int64)
        for n in range(1, t):
            F = step(F, g)
            if n >= s:
                H = np.maximum(H, q * F - (n - s) * p)
        V = g['V']
        src = np.concatenate([g['p0'], g['p1'][g['has1']]])
        dst = np.concatenate([np.arange(V), np.arange(V)[g['has1']]])
        wv = g['w'][dst]
        slack = H[dst] - H[src] - (q * wv - p)
        assert slack.min() >= 0, 'potential invalid'
        tight = slack == 0
        ts, td = src[tight], dst[tight]
        M = csr_matrix((np.ones(ts.size), (ts, td)), shape=(V, V))
        ncomp, lab = connected_components(M, directed=True, connection='strong')
        intra = lab[ts] == lab[td]
        outdeg = np.bincount(ts[intra], minlength=V)
        compsize = np.bincount(lab, minlength=ncomp)
        cyc_comps = np.unique(lab[ts[intra]])
        orbits, branching = [], 0
        for cid in cyc_comps:
            members = np.where(lab == cid)[0]
            if np.all(outdeg[members] == 1):
                orbits.append(int(members.size))
            else:
                branching += 1
        out[f'{k},{D}'] = dict(delta=str(lam), tight_edges=int(tight.sum()), orbit_lengths=sorted(orbits),
                               n_orbits=len(orbits), branching_sccs=branching)
        print(k, D, out[f'{k},{D}'], flush=True)
    c2 = json.load(open(os.path.join(AUDIT, 'results_uniqueness.json'), encoding='utf-8'))
    c2map = {f"{r['k']},{r['D']}": r for r in c2}
    for key, v in out.items():
        r = c2map[key]
        v['c2_orbit_lengths'] = sorted(r['orbit_lengths']) if r.get('orbit_lengths') is not None else None
        v['c2_branching'] = r['branching_sccs']
        v['match'] = (v['c2_orbit_lengths'] == v['orbit_lengths'] or (r['branching_sccs'] > 0 and v['branching_sccs'] > 0))
    out['seconds'] = round(time.time() - t0, 1)
    out_json('v_orbits.json', out)
    print(json.dumps(out, indent=1))


def orbit_words(k, D, fam):
    """Canonical (min-rotation) words of all optimal periodic orbits, or None if branching."""
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    g = window_graph(k, list(range(1, D + 1)), fam)
    R, s, t = run_dp(g)
    T = t - s
    lam = Fraction(R[t] - R[s], T)
    p, q = lam.numerator, lam.denominator
    F = np.full(g['V'], NEG, dtype=np.int64)
    F[0] = 0
    H = np.full(g['V'], NEG, dtype=np.int64)
    for n in range(1, t):
        F = step(F, g)
        if n >= s:
            H = np.maximum(H, q * F - (n - s) * p)
    V = g['V']
    src = np.concatenate([g['p0'], g['p1'][g['has1']]])
    dst = np.concatenate([np.arange(V), np.arange(V)[g['has1']]])
    slack = H[dst] - H[src] - (q * g['w'][dst] - p)
    assert slack.min() >= 0
    tight = slack == 0
    ts, td = src[tight], dst[tight]
    ncomp, lab = connected_components(csr_matrix((np.ones(ts.size), (ts, td)), shape=(V, V)),
                                      directed=True, connection='strong')
    intra = lab[ts] == lab[td]
    succ = {}
    for a, b in zip(ts[intra].tolist(), td[intra].tolist()):
        if a in succ:
            return None  # branching
        succ[a] = b
    words, seen = [], set()
    for v0 in succ:
        if v0 in seen:
            continue
        bits, v = [], v0
        while v not in seen:
            seen.add(v)
            v = succ[v]
            bits.append(str(int(g['w'][v])))
        wd = ''.join(bits)
        words.append(min(wd[i:] + wd[:i] for i in range(len(wd))))
    return sorted(words), str(lam)


def task_extras():
    out = {}
    # (H6) template test
    for k, m in ((3, 12), (5, 8)):
        A, sizes = apfree(k, m)
        halves = A[:sizes[m]]
        pc = np.bitwise_count(halves).astype(np.int64)
        tmpl = [int(x) for x in halves[pc == pc.max()]]
        cand = np.array(sorted({int(x) for x in halves if any((int(x) & t) == int(x) for t in tmpl)}), dtype=np.uint64)
        cpc = np.bitwise_count(cand).astype(np.int64)
        CL, CR = crossing(k, m)
        best = 0
        for L in cand:
            comp = compat(int(L), cand, CL, CR)
            best = max(best, int(np.bitwise_count(L)) + int(cpc[comp].max()))
        out[f'template_{k}_{m}'] = dict(templates=len(tmpl), candidates=int(cand.size), best=best)
    # (H5) ternary saturation lemma, t <= 7
    sat = {}
    for t in range(1, 8):
        N = 3 ** t
        C = [x for x in range(N) if all(((x // 3 ** i) % 3) < 2 for i in range(t))]
        Cs = set(C)
        blocked = {2 * b - a for a in C for b in C if a < b}
        sat[t] = all(x in blocked for x in range(N) if x not in Cs)
    out['saturation_lemma_t_le_7'] = sat
    # 19-periodic optimal words avoid every d not 0 mod 19 (gives 6/19 for D <= 18)
    fam3 = apfree(3, 27)[0]
    w13, lam13 = orbit_words(3, 13, fam3)
    out['orbits_3_13'] = w13
    out['orbits_3_13_avoid_all_d_not_0_mod_19'] = [
        all(not (int(w[x]) and int(w[(x + d) % 19]) and int(w[(x + 2 * d) % 19])) for d in range(1, 19) for x in range(19))
        for w in w13]
    # Raff-Zeilberger 2024 addendum lists vs own orbit words of the searched length
    txt = open(os.path.join(AUDIT, 'literature_downloads', 'oENDREplus1.txt'), encoding='utf-8').read()
    blocks = re.findall(r'D=(\d+)\s*(\{.*?\})', txt, re.S)
    add = {}
    for Dstr, body in blocks:
        ws = [''.join(re.findall(r'[01]', w)) for w in re.findall(r'\[(.*?)\]', body, re.S)]
        add[int(Dstr)] = sorted(min(w[i:] + w[:i] for i in range(len(w))) for w in ws)
    cmp = {}
    for D, ws in sorted(add.items()):
        res = orbit_words(3, D, fam3)
        mine = res[0] if res else None
        Lw = len(ws[0])
        mine_L = sorted(w for w in mine if len(w) == Lw) if mine is not None else None
        cmp[D] = dict(addendum=ws, mine_same_length=mine_L, equal=(mine_L == ws),
                      mine_other_lengths=sorted(w for w in mine if len(w) != Lw) if mine else None)
    out['addendum_vs_mine'] = cmp
    out['addendum_all_equal'] = all(v['equal'] for v in cmp.values())
    out_json('v_extras.json', out)
    print(json.dumps({k: v for k, v in out.items() if k != 'addendum_vs_mine'}, indent=1))
    print({D: (v['equal'], len(v['addendum']), None if v['mine_other_lengths'] is None else len(v['mine_other_lengths'])) for D, v in cmp.items()})


def decide_p19(p, tl, D=19):
    from scipy.optimize import milp, LinearConstraint, Bounds
    t1 = time.time()
    need = (8 * p) // 27 + 1
    edges = {frozenset((x + j * d) % p for j in range(3)) for d in range(1, D + 1) for x in range(p)}
    rows, ub = [], []
    for e in edges:
        v = np.zeros(p)
        v[list(e)] = 1
        rows.append(v)
        ub.append(len(e) - 1)
    rows.append(np.ones(p))
    cons = [LinearConstraint(np.array(rows), np.r_[np.full(len(ub), -np.inf), need], np.r_[np.array(ub, float), np.inf])]
    lb = np.zeros(p)
    lb[0] = 1
    res = milp(-np.ones(p), constraints=cons, integrality=np.ones(p), bounds=Bounds(lb, np.ones(p)),
               options={'time_limit': tl, 'mip_rel_gap': 0.0})
    verdict = {2: 'proved: no word beats 8/27', 0: 'FOUND a word beating 8/27', 1: 'undecided (time limit)'}.get(res.status, f'status {res.status}')
    word = ''.join(map(str, np.round(res.x).astype(int))) if res.status == 0 else ''
    return p, dict(need=need, status=int(res.status), verdict=verdict, word=word, sec=round(time.time() - t1, 1))


def task_p19par():
    from concurrent.futures import ProcessPoolExecutor
    lo, hi, tl = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    out = {}
    with ProcessPoolExecutor(max_workers=hi - lo + 1) as ex:
        for p, r in ex.map(decide_p19, range(lo, hi + 1), [tl] * (hi - lo + 1)):
            out[p] = r
            print(p, r, flush=True)
    out_json(f'v_p19par_{lo}_{hi}.json', out)


def task_p19ext():
    """Decision 'does some period-p word (D=19) have more than 8p/27 ones?' by MILP,
    p = 41..68, time-limited per period (status 2 = proved infeasible)."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    D = 19
    lo, hi, tl = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    out = {}
    for p in range(lo, hi + 1):
        t1 = time.time()
        need = (8 * p) // 27 + 1
        edges = {frozenset((x + j * d) % p for j in range(3)) for d in range(1, D + 1) for x in range(p)}
        rows = []
        ub = []
        for e in edges:
            v = np.zeros(p)
            v[list(e)] = 1
            rows.append(v)
            ub.append(len(e) - 1)
        rows.append(np.ones(p))
        cons = [LinearConstraint(np.array(rows), np.r_[np.full(len(ub), -np.inf), need], np.r_[np.array(ub, float), np.inf])]
        lb = np.zeros(p)
        lb[0] = 1
        res = milp(-np.ones(p), constraints=cons, integrality=np.ones(p), bounds=Bounds(lb, np.ones(p)),
                   options={'time_limit': tl, 'mip_rel_gap': 0.0})
        verdict = {2: 'proved: no word beats 8/27', 0: 'FOUND a word beating 8/27', 1: 'undecided (time limit)'}.get(res.status, f'status {res.status}')
        word = ''.join(map(str, np.round(res.x).astype(int))) if res.status == 0 else ''
        out[p] = dict(need=need, status=int(res.status), verdict=verdict, word=word, sec=round(time.time() - t1, 1))
        print(p, out[p], flush=True)
        out_json(f'v_p19ext_{lo}_{hi}.json', out)


if __name__ == '__main__':
    {'p19ext': task_p19ext, 'p19par': task_p19par, 'extras': task_extras, 'enum': task_enum, 'density': task_density, 'half': task_half, 'sandwich': task_sandwich,
     'p19': task_p19, 'cores': task_cores, 'orbits': task_orbits}[sys.argv[1]]()
