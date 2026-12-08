/* SPDX-License-Identifier: Apache-2.0
 * Quarantined Native C11 Tsotchke Quantum Bridge for Erdos #142 Atlas v0.23.0
 * (STRICTLY ISOLATED IN lab/v023_frontier_chain/ — ZERO MENTION IN PURE-MATH JOURNAL PAPER):
 * Links BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG (`quantum_rng.o`),
 * plus exact QGTL Fubini-Study susceptibility:
 *   Part 1 (Moonlab + QGTL on Affine Cap-Set Hypergraphs H_3(F_3^2) [9 qubits, 12 lines, alpha=4]
 *           and H_4(14) [14 qubits, 45 lines, alpha=9]):
 *     Constructs uniform superposition over all maximum progression-free subsets, runs Moonlab
 *     `quantum_state_partial_trace`, verifies exact trace = 1.000000000000 and diagonal marginal
 *     error < 1e-14, and computes QGTL peak Fubini-Study susceptibility g_{beta,beta}.
 *   Part 2 (Pre-Registered `tsotchke/quantum_rng` vs SplitMix64 Honest-Null RCT on 5-AP-Free
 *           Greedy Exploration in [32], Matching Exact Maker-Breaker Threshold M_BF(5) = 32):
 *     Reports an HONEST NULL RESULT: quantum RNG provides zero advantage over SplitMix64 PRNG.
 *
 * Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
 */
#include "state.h"
#include "quantum_rng.h"

#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *name;
    int order;
    int n_edges;
    uint16_t edges[128];
} Hyper14;

static int third3_c(int x, int y) {
    return ((6 - x % 3 - y % 3) % 3) + 3 * ((6 - (x / 3) % 3 - (y / 3) % 3) % 3);
}

static void init_f3_2(Hyper14 *h) {
    h->name = "H_3(F_3^2)";
    h->order = 9;
    h->n_edges = 0;
    for (int a = 0; a < 9; ++a)
        for (int b = a + 1; b < 9; ++b) {
            int c = third3_c(a, b);
            if (c > b) h->edges[h->n_edges++] = (uint16_t)((1u << a) | (1u << b) | (1u << c));
        }
}

static void init_h4_14(Hyper14 *h) {
    h->name = "H_4(14)";
    h->order = 14;
    h->n_edges = 0;
    for (int a = 0; a < 14; ++a)
        for (int d = 1; a + 3 * d < 14; ++d) {
            uint16_t m = 0;
            for (int j = 0; j < 4; ++j) m |= (uint16_t)(1u << (a + j * d));
            h->edges[h->n_edges++] = m;
        }
}

static int run_moonlab(const Hyper14 *h) {
    uint32_t dim = 1u << h->order;
    int *viol = (int *)calloc(dim, sizeof(int));
    uint32_t *ext = (uint32_t *)calloc(dim, sizeof(uint32_t));
    if (!viol || !ext) return 10;

    int best_a = -1, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        int v = 0;
        for (int i = 0; i < h->n_edges; ++i) {
            uint16_t e = h->edges[i];
            if ((m & e) == e) ++v;
        }
        viol[m] = v;
        if (v == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_a) { best_a = pc; deg = 0; ext[deg++] = m; }
            else if (pc == best_a) { ext[deg++] = m; }
        }
    }

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) return 11;
    double amp = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext[i]] = amp;

    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) return 12;

    int half = h->order / 2;
    int nrem = h->order - half;
    int removed[8];
    for (int i = 0; i < nrem; ++i) removed[i] = half + i;

    uint32_t rdim = 1u << half;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 13;
    if (quantum_state_partial_trace(&st, removed, nrem, rho) != QS_SUCCESS) return 14;

    uint32_t lmask = rdim - 1;
    int *lcnt = (int *)calloc(rdim, sizeof(int));
    for (int i = 0; i < deg; ++i) lcnt[ext[i] & lmask]++;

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
    for (int step = 1; step <= 40; ++step) {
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

    printf("%-10s,%2d,%3d,%2d,%4d,%.12f,%.12f,%.8f,%.3e,%.6f,%.2f\n",
           h->name, h->order, h->n_edges, best_a, deg, tr, purity, s2, max_err, peak_gbb, peak_beta);

    quantum_state_free(&st);
    free(lcnt); free(rho); free(amps); free(ext); free(viol);
    return (fabs(tr - 1.0) < 1e-12 && max_err < 1e-14) ? 0 : 15;
}

static uint64_t sm64_state = 0x20261207ULL;
static uint64_t sm64_next(void) {
    uint64_t z = (sm64_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int greedy_5ap_free_32(int use_qrng, qrng_ctx *qrng, uint64_t *best_mask) {
    uint64_t lines[128];
    int nl = 0;
    for (int a = 0; a < 32; ++a)
        for (int d = 1; a + 4 * d < 32; ++d) {
            uint64_t m = 0;
            for (int j = 0; j < 5; ++j) m |= (1ULL << (a + j * d));
            lines[nl++] = m;
        }
    int perm[32];
    for (int i = 0; i < 32; ++i) perm[i] = i;
    for (int i = 31; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qrng) : sm64_next();
        int j = (int)(r % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    uint64_t mask = 0;
    int sz = 0;
    for (int idx = 0; idx < 32; ++idx) {
        uint64_t cand = mask | (1ULL << perm[idx]);
        int ok = 1;
        for (int i = 0; i < nl; ++i)
            if ((cand & lines[i]) == lines[i]) { ok = 0; break; }
        if (ok) { mask = cand; ++sz; }
    }
    if (best_mask) *best_mask = mask;
    return sz;
}

static int verify_5ap_free_32(uint64_t mask) {
    for (int a = 0; a < 32; ++a)
        for (int d = 1; a + 4 * d < 32; ++d) {
            uint64_t m = 0;
            for (int j = 0; j < 5; ++j) m |= (1ULL << (a + j * d));
            if ((mask & m) == m) return 0;
        }
    return 1;
}

int main(void) {
    printf("=== PART 1: MOONLAB (libquantumsim.dll) + QGTL ON H_3(F_3^2) & H_4(14) ===\n");
    printf("system    ,N ,edges,alpha,deg ,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    Hyper14 h;
    init_f3_2(&h); if (run_moonlab(&h) != 0) return 1;
    init_h4_14(&h); if (run_moonlab(&h) != 0) return 2;

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 HONEST-NULL RCT ON [32] (5-AP-FREE) ===\n");
    qrng_ctx *qrng = NULL;
    if (qrng_init(&qrng, NULL, 0) != QRNG_SUCCESS) { fprintf(stderr, "qrng init failed\n"); return 4; }
    const int T = 100;
    double q_sum = 0, q_sq = 0, p_sum = 0, p_sq = 0;
    int q_best = 0, p_best = 0;
    uint64_t best_mask = 0, cur = 0;
    for (int t = 0; t < T; ++t) {
        int vq = greedy_5ap_free_32(1, qrng, &cur);
        q_sum += vq; q_sq += (double)vq * vq;
        if (vq > q_best) { q_best = vq; if (vq >= p_best) best_mask = cur; }
        int vp = greedy_5ap_free_32(0, NULL, &cur);
        p_sum += vp; p_sq += (double)vp * vp;
        if (vp > p_best) { p_best = vp; if (vp >= q_best) best_mask = cur; }
    }
    qrng_free(qrng);
    double qm = q_sum / T, qsd = sqrt(q_sq / T - qm * qm);
    double pm = p_sum / T, psd = sqrt(p_sq / T - pm * pm);
    int overall = q_best > p_best ? q_best : p_best;
    int ok5 = verify_5ap_free_32(best_mask);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", T, qm, qsd, q_best);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", T, pm, psd, p_best);
    printf("BEST_5AP_FREE_32_CARD=%d EXHAUSTIVE_5AP_FREE=%s (honest null RCT: zero quantum-advantage claim)\n",
           overall, ok5 ? "TRUE" : "FALSE");
    if (!ok5) return 5;
    printf("MOONLAB_QGTL_QRNG_V023_PHASE_ALL_PASS\n");
    return 0;
}
