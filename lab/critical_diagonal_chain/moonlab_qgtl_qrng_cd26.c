/* SPDX-License-Identifier: Apache-2.0
 * STRICTLY QUARANTINED Exploratory Bridge:
 * Native C11 + Moonlab (`libquantumsim.dll`) + QGTL Fubini-Study Susceptibility +
 * Tsotchke Quantum RNG (`quantum_rng.c`) Pre-Registered Null RCT for the CD26 Chain.
 *
 * Epistemic Quarantine: NOT cited as a proof dependency in pure-math Paper 16.
 *
 * Part 1 (Moonlab + QGTL):
 *   - Constructs exact N-qubit uniform extremal independent-set ground states |Psi_ext>
 *     inside native Moonlab `libquantumsim.dll` on:
 *       1) AG(2, 4) = Lines(F_4^2) (N = 16, 20 affine lines, exact max cap alpha = 9!)
 *       2) H_5(9) (N = 9, 6 five-APs, Degree-8 critical-diagonal benchmark)
 *       3) H_5(10) (N = 10, 10 five-APs, Degree-8 critical-diagonal benchmark)
 *   - Computes exact bipartite partial trace rho_L, purity Tr(rho_L^2), Renyi-2 entropy S_2,
 *     verifies diagonal marginals against exact combinatorics to < 1e-12, and computes exact
 *     QGTL Fubini-Study susceptibility peak g_{bb}^{max}.
 *
 * Part 2 (Pre-Registered Honest Null QRNG vs SplitMix64 RCT):
 *   - 60 trials each of randomized greedy maximal line-free cap saturation on AG(2, 4)
 *     and maximal 3-AP-free saturation on [0, 64), reporting Welch z-statistic under
 *     pre-registered honest null expectation (zero quantum speedup claimed).
 */
#include "state.h"
#include "quantum_rng.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int f4_add1(int a, int b) { return (a & 3) ^ (b & 3); }
static int f4_mul_w1(int a) { int t = a & 3; return t == 0 ? 0 : (t == 1 ? 2 : (t == 2 ? 3 : 1)); }
static int f4_mul_w21(int a) { int t = a & 3; return t == 0 ? 0 : (t == 1 ? 3 : (t == 2 ? 1 : 2)); }

static int build_ag24_edges(uint32_t *edges) {
    int cnt = 0;
    for (int x = 0; x < 16; ++x) {
        for (int y = x + 1; y < 16; ++y) {
            int a0 = x & 3, b0 = y & 3, a1 = (x >> 2) & 3, b1 = (y >> 2) & 3;
            int c = f4_add1(a0, f4_mul_w1(f4_add1(a0, b0))) + 4 * f4_add1(a1, f4_mul_w1(f4_add1(a1, b1)));
            int d = f4_add1(a0, f4_mul_w21(f4_add1(a0, b0))) + 4 * f4_add1(a1, f4_mul_w21(f4_add1(a1, b1)));
            uint32_t m = (1U << x) | (1U << y) | (1U << c) | (1U << d);
            int dup = 0;
            for (int i = 0; i < cnt; ++i) if (edges[i] == m) { dup = 1; break; }
            if (!dup) edges[cnt++] = m;
        }
    }
    return cnt;
}

static int build_5ap_edges(int N, uint32_t *edges) {
    int cnt = 0;
    for (int a = 0; a < N; ++a) {
        for (int d = 1; a + 4 * d < N; ++d) {
            uint32_t m = 0;
            for (int j = 0; j < 5; ++j) m |= (1U << (a + j * d));
            edges[cnt++] = m;
        }
    }
    return cnt;
}

static int probe_hypergraph_moonlab(const char *label, int N, const uint32_t *edges, int n_edges) {
    uint32_t dim = 1U << N;
    uint16_t *e_cnt = (uint16_t *)calloc(dim, sizeof(uint16_t));
    if (!e_cnt) return 10;

    int best_r = 0, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        uint16_t c = 0;
        for (int i = 0; i < n_edges; ++i) {
            if ((m & edges[i]) == edges[i]) ++c;
        }
        e_cnt[m] = c;
        if (c == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_r) { best_r = pc; deg = 1; }
            else if (pc == best_r) { ++deg; }
        }
    }

    uint32_t *ext_masks = (uint32_t *)malloc((size_t)deg * sizeof(uint32_t));
    int idx = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        if (e_cnt[m] == 0 && __builtin_popcount(m) == best_r) ext_masks[idx++] = m;
    }

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    double amp_val = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext_masks[i]] = amp_val + 0.0 * I;

    quantum_state_t st;
    if (quantum_state_init(&st, (size_t)N) != QS_SUCCESS) {
        fprintf(stderr, "Moonlab init failed on %s\n", label);
        return 11;
    }
    memcpy(st.amplitudes, amps, (size_t)dim * sizeof(complex_t));

    int half = N / 2;
    int n_removed = N - half;
    int removed[16];
    for (int i = 0; i < n_removed; ++i) removed[i] = half + i;

    uint32_t rdim = 1U << half;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (quantum_state_partial_trace(&st, removed, n_removed, rho) != QS_SUCCESS) {
        fprintf(stderr, "Moonlab partial trace failed on %s\n", label);
        return 12;
    }

    uint32_t lmask = rdim - 1U;
    int *lcounts = (int *)calloc(rdim, sizeof(int));
    for (int i = 0; i < deg; ++i) lcounts[ext_masks[i] & lmask]++;

    double trace_rho = 0.0, purity = 0.0, max_diag_err = 0.0;
    for (uint32_t i = 0; i < rdim; ++i) {
        double diag = creal(rho[(size_t)i * rdim + i]);
        trace_rho += diag;
        double err = fabs(diag - (double)lcounts[i] / (double)deg);
        if (err > max_diag_err) max_diag_err = err;
        for (uint32_t j = 0; j < rdim; ++j) {
            complex_t v = rho[(size_t)i * rdim + j];
            purity += creal(v) * creal(v) + cimag(v) * cimag(v);
        }
    }
    double s2 = (purity > 0.0) ? -log2(purity) : 0.0;
    if (fabs(s2) < 1e-14) s2 = 0.0;
    if (max_diag_err > 1e-12 || fabs(trace_rho - 1.0) > 1e-12) {
        fprintf(stderr, "Moonlab trace/diag err on %s\n", label);
        return 13;
    }

    double peak_gbb = 0.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 60; ++bi) {
        double beta = 0.05 * bi;
        double e_min = 1e9;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = 5.0 * e_cnt[m] - (double)__builtin_popcount(m);
            if (e < e_min) e_min = e;
        }
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = 5.0 * e_cnt[m] - (double)__builtin_popcount(m);
            double w = exp(-beta * (e - e_min));
            Z += w; m1 += w * e; m2 += w * e * e;
        }
        double mean = m1 / Z;
        double gbb = 0.25 * ((m2 / Z) - mean * mean);
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("%-10s,%2d,%2d,%2d,%5d,%.10f,%.8f,%.3e,%.6f,%.2f\n",
           label, N, n_edges, best_r, deg, purity, s2, max_diag_err, peak_gbb, peak_beta);

    free(lcounts); free(rho); quantum_state_free(&st); free(amps); free(e_cnt); free(ext_masks);
    return 0;
}

typedef struct { int use_qrng; qrng_ctx *qctx; uint64_t state; } RngSrc;

static uint64_t rng_next(RngSrc *r) {
    if (r->use_qrng) return qrng_uint64(r->qctx);
    uint64_t z = (r->state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int greedy_ag24_trial(const uint32_t *edges, int n_edges, RngSrc *r) {
    int perm[16];
    for (int i = 0; i < 16; ++i) perm[i] = i;
    for (int i = 15; i > 0; --i) {
        int j = (int)(rng_next(r) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint32_t mask = 0;
    int card = 0;
    for (int i = 0; i < 16; ++i) {
        uint32_t cand = mask | (1U << perm[i]);
        int ok = 1;
        for (int e = 0; e < n_edges; ++e) {
            if ((cand & edges[e]) == edges[e]) { ok = 0; break; }
        }
        if (ok) { mask = cand; ++card; }
    }
    return card;
}

static int greedy_sat3_64_trial(RngSrc *r) {
    int perm[64];
    for (int i = 0; i < 64; ++i) perm[i] = i;
    for (int i = 63; i > 0; --i) {
        int j = (int)(rng_next(r) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint8_t inA[64] = {0};
    int card = 0;
    for (int i = 0; i < 64; ++i) {
        int x = perm[i];
        int bad = 0;
        for (int a = 0; a < 64 && !bad; ++a) {
            if (!inA[a]) continue;
            for (int b = a + 1; b < 64; ++b) {
                if (!inA[b]) continue;
                if (x + b == 2 * a || a + b == 2 * x || a + x == 2 * b) { bad = 1; break; }
            }
        }
        if (!bad) { inA[x] = 1; ++card; }
    }
    return card;
}

static void run_rct_pair(const char *label, int trials, const int *q_vals, const int *s_vals) {
    double mq = 0.0, ms = 0.0;
    for (int i = 0; i < trials; ++i) { mq += q_vals[i]; ms += s_vals[i]; }
    mq /= trials; ms /= trials;
    double vq = 0.0, vs = 0.0;
    for (int i = 0; i < trials; ++i) {
        vq += (q_vals[i] - mq) * (q_vals[i] - mq);
        vs += (s_vals[i] - ms) * (s_vals[i] - ms);
    }
    vq /= (trials - 1); vs /= (trials - 1);
    double se = sqrt((vq + vs) / trials);
    double z = (se > 1e-12) ? (mq - ms) / se : 0.0;
    printf("RCT %-14s trials=%d qrng_mean=%.4f (sd=%.4f) splitmix_mean=%.4f (sd=%.4f) welch_z=%.4f [HONEST_NULL_QUARANTINED]\n",
           label, trials, mq, sqrt(vq), ms, sqrt(vs), z);
}

int main(void) {
    printf("=== QUARANTINED MOONLAB + QGTL + TSOTCHKE QRNG BRIDGE: CD26 CHAIN ===\n");
    printf("label,N,edges,alpha,deg,purity,S2_bits,max_diag_err,peak_gbb,peak_beta\n");

    uint32_t ag_edges[32];
    int n_ag = build_ag24_edges(ag_edges);
    if (n_ag != 20) return 1;
    if (probe_hypergraph_moonlab("AG(2,4)", 16, ag_edges, n_ag) != 0) return 2;

    uint32_t h5_9[32];
    int n_h5_9 = build_5ap_edges(9, h5_9);
    if (probe_hypergraph_moonlab("H_5(9)", 9, h5_9, n_h5_9) != 0) return 3;

    uint32_t h5_10[32];
    int n_h5_10 = build_5ap_edges(10, h5_10);
    if (probe_hypergraph_moonlab("H_5(10)", 10, h5_10, n_h5_10) != 0) return 4;

    qrng_ctx *qctx = NULL;
    uint8_t seed[32];
    for (int i = 0; i < 32; ++i) seed[i] = (uint8_t)(0xA5 ^ (i * 19 + 7));
    if (qrng_init(&qctx, seed, sizeof(seed)) != QRNG_SUCCESS || !qctx) {
        fprintf(stderr, "tsotchke/quantum_rng init failed\n");
        return 5;
    }
    RngSrc r_q = {1, qctx, 0};
    RngSrc r_s = {0, NULL, 0xC0FFEE1422026ULL};

    int q_ag[60], s_ag[60], q_64[60], s_64[60];
    for (int i = 0; i < 60; ++i) {
        q_ag[i] = greedy_ag24_trial(ag_edges, n_ag, &r_q);
        s_ag[i] = greedy_ag24_trial(ag_edges, n_ag, &r_s);
        q_64[i] = greedy_sat3_64_trial(&r_q);
        s_64[i] = greedy_sat3_64_trial(&r_s);
    }
    run_rct_pair("AG(2,4)_cap", 60, q_ag, s_ag);
    run_rct_pair("Sat3_[0,64)", 60, q_64, s_64);
    qrng_free(qctx);

    printf("MOONLAB_QGTL_QRNG_CD26_ALL_PASS\n");
    return 0;
}
