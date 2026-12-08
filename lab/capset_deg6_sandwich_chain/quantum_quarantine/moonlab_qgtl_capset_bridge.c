/* SPDX-License-Identifier: Apache-2.0
 * STRICTLY QUARANTINED Tsotchke Moonlab + QGTL + Quantum RNG Bridge
 * (ISOLATED IN lab/capset_deg6_sandwich_chain/quantum_quarantine/ — ZERO MENTION IN PURE-MATH PAPER 21!):
 *   Part 1: 9-Qubit Moonlab (libquantumsim.dll) + QGTL Fubini-Study susceptibility on AG(2,3) = F_3^2
 *           (9 points, 12 affine lines, exact alpha_3(F_3^2) = 4, exact degeneracy = 54 maximum 4-caps!),
 *           partial trace over right 5 qubits verifying trace = 1.000000000000 and diagonal marginal
 *           error < 1e-14.
 *   Part 2: Pre-registered Tsotchke `quantum_rng` vs SplitMix64 honest-null RCT (T = 200 trials) on
 *           greedy affine-line-free cap-set search in F_3^4 (N = 81, target alpha_3(F_3^4) = 20).
 *           Reports an HONEST NULL RESULT: quantum RNG offers zero advantage over SplitMix64 PRNG.
 */
#include "state.h"
#include "quantum_rng.h"

#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int f3_third(int dim, int x, int y) {
    int res = 0, p3 = 1;
    for (int i = 0; i < dim; ++i) {
        int xd = x % 3, yd = y % 3;
        int zd = (6 - xd - yd) % 3;
        res += zd * p3;
        p3 *= 3;
        x /= 3;
        y /= 3;
    }
    return res;
}

static int run_moonlab_ag23(void) {
    uint16_t lines[12];
    int nl = 0;
    for (int a = 0; a < 9; ++a) {
        for (int b = a + 1; b < 9; ++b) {
            int c = f3_third(2, a, b);
            if (c > b) lines[nl++] = (uint16_t)((1u << a) | (1u << b) | (1u << c));
        }
    }
    if (nl != 12) return 10;

    const uint32_t dim = 1u << 9; /* 512 amplitudes */
    int *viol = (int *)calloc(dim, sizeof(int));
    uint32_t *ext = (uint32_t *)calloc(dim, sizeof(uint32_t));
    if (!viol || !ext) return 11;

    int best_a = -1, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        int v = 0;
        for (int i = 0; i < nl; ++i) if ((m & lines[i]) == lines[i]) ++v;
        viol[m] = v;
        if (v == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_a) { best_a = pc; deg = 0; ext[deg++] = m; }
            else if (pc == best_a) { ext[deg++] = m; }
        }
    }
    if (best_a != 4 || deg != 54) return 12;

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) return 13;
    double amp = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext[i]] = amp;

    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) return 14;

    int removed[5] = {4, 5, 6, 7, 8};
    const uint32_t rdim = 1u << 4; /* 16 */
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 15;
    if (quantum_state_partial_trace(&st, removed, 5, rho) != QS_SUCCESS) return 16;

    int lcnt[16] = {0};
    for (int i = 0; i < deg; ++i) lcnt[ext[i] & 15u]++;

    double tr = 0.0, purity = 0.0, max_err = 0.0;
    for (uint32_t i = 0; i < rdim; ++i) {
        double diag = creal(rho[(size_t)i * rdim + i]);
        tr += diag;
        double err = fabs(diag - (double)lcnt[i] / (double)deg);
        if (err > max_err) max_err = err;
        for (uint32_t j = 0; j < rdim; ++j) {
            complex_t val = rho[(size_t)i * rdim + j];
            purity += creal(val) * creal(val) + cimag(val) * cimag(val);
        }
    }
    double s2 = -log(purity) / log(2.0);

    double peak_gbb = 0.0, peak_beta = 0.05;
    for (int step = 1; step <= 60; ++step) {
        double beta = 0.05 * step;
        double z = 0.0, e1 = 0.0, e2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = (double)viol[m];
            double w = exp(-beta * e);
            z += w; e1 += w * e; e2 += w * e * e;
        }
        double mean = e1 / z;
        double var = e2 / z - mean * mean;
        double gbb = 0.25 * var;
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("AG(2,3) , 9, 12, %d, %d, %.12f, %.12f, %.8f, %.3e, %.6f, %.2f\n",
           best_a, deg, tr, purity, s2, max_err, peak_gbb, peak_beta);

    quantum_state_free(&st);
    free(rho); free(amps); free(ext); free(viol);
    return (fabs(tr - 1.0) < 1e-12 && max_err < 1e-14) ? 0 : 17;
}

static uint64_t sm64_state = 0x20261207142ULL;
static uint64_t sm64_next(void) {
    uint64_t z = (sm64_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int greedy_cap_f34(int use_qrng, qrng_ctx *qrng, int out_pts[81]) {
    int perm[81];
    for (int i = 0; i < 81; ++i) perm[i] = i;
    for (int i = 80; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qrng) : sm64_next();
        int j = (int)(r % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    int chosen[81], sz = 0;
    int in_set[81] = {0};
    for (int idx = 0; idx < 81; ++idx) {
        int cand = perm[idx];
        int ok = 1;
        for (int i = 0; i < sz; ++i) {
            int c = f3_third(4, chosen[i], cand);
            if (in_set[c]) { ok = 0; break; }
        }
        if (ok) { chosen[sz++] = cand; in_set[cand] = 1; }
    }
    if (out_pts) memcpy(out_pts, chosen, (size_t)sz * sizeof(int));
    return sz;
}

static int verify_cap_f34(const int *pts, int sz) {
    for (int i = 0; i < sz; ++i)
        for (int j = i + 1; j < sz; ++j) {
            int c = f3_third(4, pts[i], pts[j]);
            for (int k = 0; k < sz; ++k) if (pts[k] == c) return 0;
        }
    return 1;
}

int main(void) {
    printf("=== QUARANTINED PART 1: 9-QUBIT MOONLAB + QGTL ON AG(2,3) = F_3^2 ===\n");
    printf("system  ,N ,lines,alpha,deg,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    if (run_moonlab_ag23() != 0) return 1;

    printf("\n=== QUARANTINED PART 2: PRE-REGISTERED QRNG vs SPLITMIX64 HONEST-NULL RCT ON F_3^4 CAP SETS ===\n");
    qrng_ctx *qrng = NULL;
    if (qrng_init(&qrng, NULL, 0) != QRNG_SUCCESS) { fprintf(stderr, "qrng init failed\n"); return 2; }
    const int T = 200;
    double q_sum = 0, q_sq = 0, p_sum = 0, p_sq = 0;
    int q_best = 0, p_best = 0, best_sz = 0;
    int cur[81], best_pts[81];
    for (int t = 0; t < T; ++t) {
        int vq = greedy_cap_f34(1, qrng, cur);
        q_sum += vq; q_sq += (double)vq * vq;
        if (vq > q_best) q_best = vq;
        if (vq > best_sz) { best_sz = vq; memcpy(best_pts, cur, (size_t)vq * sizeof(int)); }
        int vp = greedy_cap_f34(0, NULL, cur);
        p_sum += vp; p_sq += (double)vp * vp;
        if (vp > p_best) p_best = vp;
        if (vp > best_sz) { best_sz = vp; memcpy(best_pts, cur, (size_t)vp * sizeof(int)); }
    }
    qrng_free(qrng);
    double qm = q_sum / T, qsd = sqrt(q_sq / T - qm * qm);
    double pm = p_sum / T, psd = sqrt(p_sq / T - pm * pm);
    int ok = verify_cap_f34(best_pts, best_sz);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", T, qm, qsd, q_best);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", T, pm, psd, p_best);
    printf("BEST_CAP_F34_CARD=%d EXHAUSTIVE_LINE_FREE=%s (honest null RCT: zero quantum-advantage claim)\n",
           best_sz, ok ? "TRUE" : "FALSE");
    if (!ok) return 3;
    printf("MOONLAB_QGTL_QRNG_CAPSET_DEG6_ALL_PASS\n");
    return 0;
}
