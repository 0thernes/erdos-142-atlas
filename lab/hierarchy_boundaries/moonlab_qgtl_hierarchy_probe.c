/* SPDX-License-Identifier: Apache-2.0
 * STRICTLY QUARANTINED EXPLORATORY PROBE (NOT CITED IN PURE-MATH PAPER 13!):
 * Native ISO C11 + Moonlab (`libquantumsim.dll`) + QGTL Fubini-Study Metric +
 * Tsotchke Quantum RNG (`quantum_rng.c`) Probe for the 4-Link Hierarchy Boundaries Chain:
 *
 * Part 1: Native Moonlab exact ground-state entanglement (purity Tr(rho_L^2), Renyi-2 S_2)
 *   & QGTL Fubini-Study susceptibility g_{bb}^{max} across:
 *   - Link 2A: Affine-line cap-set hypergraph H_3(F_3^2) (9 qubits, 12 lines, alpha_3 = 4)
 *   - Link 1:  Cyclic H_3(Z/pZ) prime phase boundary (p = 5, 7, 11)
 *   - Link 4:  Interval H_3(N) Q8 sequence (N = 9, 10, 12, 13)
 *
 * Part 2: Pre-Registered 50v50 tsotchke/quantum_rng vs SplitMix64 RCT on maximal 3-AP-free
 *   sets in F_3^3 (27 points, alpha_3 = 9) and interval [0, 50) (r_3(50) = 16),
 *   reporting Welch z-statistic with honest null expectation.
 */
#include "state.h"
#include "quantum_rng.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int build_3ap_hyperedges(int mode, int N, uint32_t *edges, int max_edges) {
    /* mode 0: interval H_3(N); mode 1: cyclic H_3(Z/NZ); mode 2: F_3^2 (N=9) */
    int cnt = 0;
    if (mode == 2) {
        for (int a = 0; a < 9; ++a) {
            for (int b = a + 1; b < 9; ++b) {
                int c0 = (6 - (a % 3) - (b % 3)) % 3;
                int c1 = (6 - (a / 3) - (b / 3)) % 3;
                int c = c0 + 3 * c1;
                if (c <= b) continue;
                uint32_t m = (1U << a) | (1U << b) | (1U << c);
                if (cnt < max_edges) edges[cnt++] = m;
            }
        }
        return cnt;
    }
    for (int a = 0; a < N; ++a) {
        if (mode == 1) {
            for (int d = 1; d <= (N - 1) / 2; ++d) {
                int b = (a + d) % N, c = (a + 2 * d) % N;
                uint32_t m = (1U << a) | (1U << b) | (1U << c);
                if (__builtin_popcount(m) != 3) continue;
                int dup = 0;
                for (int i = 0; i < cnt; ++i) if (edges[i] == m) { dup = 1; break; }
                if (!dup && cnt < max_edges) edges[cnt++] = m;
            }
        } else {
            for (int d = 1; a + 2 * d < N; ++d) {
                uint32_t m = (1U << a) | (1U << (a + d)) | (1U << (a + 2 * d));
                if (cnt < max_edges) edges[cnt++] = m;
            }
        }
    }
    return cnt;
}

static int probe_moonlab_3ap(const char *label, int mode, int N) {
    uint32_t edges[512];
    int n_edges = build_3ap_hyperedges(mode, N, edges, 512);
    uint32_t dim = 1U << N;
    uint16_t *ap_cnt = (uint16_t *)calloc(dim, sizeof(uint16_t));
    if (!ap_cnt) return 10;

    int best_r = 0, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        uint16_t c = 0;
        for (int i = 0; i < n_edges; ++i) if ((m & edges[i]) == edges[i]) ++c;
        ap_cnt[m] = c;
        if (c == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_r) { best_r = pc; deg = 1; }
            else if (pc == best_r) { ++deg; }
        }
    }

    uint32_t *ext = (uint32_t *)malloc((size_t)deg * sizeof(uint32_t));
    int idx = 0;
    for (uint32_t m = 0; m < dim; ++m)
        if (ap_cnt[m] == 0 && __builtin_popcount(m) == best_r) ext[idx++] = m;

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    double amp_val = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext[i]] = amp_val + 0.0 * I;

    quantum_state_t st;
    if (quantum_state_init(&st, (size_t)N) != QS_SUCCESS) return 11;
    memcpy(st.amplitudes, amps, (size_t)dim * sizeof(complex_t));

    int half = N / 2;
    int n_rem = N - half;
    int removed[16];
    for (int i = 0; i < n_rem; ++i) removed[i] = half + i;

    uint32_t rdim = 1U << half;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (quantum_state_partial_trace(&st, removed, n_rem, rho) != QS_SUCCESS) return 12;

    uint32_t lmask = rdim - 1U;
    int *lcnt = (int *)calloc(rdim, sizeof(int));
    for (int i = 0; i < deg; ++i) lcnt[ext[i] & lmask]++;

    double tr = 0.0, purity = 0.0, max_err = 0.0;
    for (uint32_t i = 0; i < rdim; ++i) {
        double diag = creal(rho[(size_t)i * rdim + i]);
        tr += diag;
        double err = fabs(diag - (double)lcnt[i] / (double)deg);
        if (err > max_err) max_err = err;
        for (uint32_t j = 0; j < rdim; ++j) {
            complex_t v = rho[(size_t)i * rdim + j];
            purity += creal(v) * creal(v) + cimag(v) * cimag(v);
        }
    }
    double s2 = (purity > 0.0) ? -log2(purity) : 0.0;
    if (fabs(s2) < 1e-14) s2 = 0.0;
    if (max_err > 1e-12 || fabs(tr - 1.0) > 1e-12) return 13;

    double peak_gbb = 0.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 60; ++bi) {
        double beta = 0.05 * bi;
        double e_min = 1e9;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = 3.0 * ap_cnt[m] - (double)__builtin_popcount(m);
            if (e < e_min) e_min = e;
        }
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = 3.0 * ap_cnt[m] - (double)__builtin_popcount(m);
            double w = exp(-beta * (e - e_min));
            Z += w; m1 += w * e; m2 += w * e * e;
        }
        double mean = m1 / Z;
        double gbb = 0.25 * ((m2 / Z) - mean * mean);
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("%-12s,%2d,%1d,%3d,%2d,%5d,%.10f,%.8f,%.3e,%.6f,%.2f\n",
           label, N, mode, n_edges, best_r, deg, purity, s2, max_err, peak_gbb, peak_beta);

    free(lcnt); free(rho); quantum_state_free(&st); free(amps); free(ap_cnt); free(ext);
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

static int forms_f3_3_line(const uint8_t *inA, int x) {
    int x0 = x % 3, x1 = (x / 3) % 3, x2 = x / 9;
    for (int y = 0; y < 27; ++y) {
        if (y == x || !inA[y]) continue;
        int y0 = y % 3, y1 = (y / 3) % 3, y2 = y / 9;
        int z0 = (6 - x0 - y0) % 3, z1 = (6 - x1 - y1) % 3, z2 = (6 - x2 - y2) % 3;
        int z = z0 + 3 * z1 + 9 * z2;
        if (z != x && z != y && inA[z]) return 1;
    }
    return 0;
}

static int forms_int_3ap(int N, const uint8_t *inA, int x) {
    for (int y = 0; y < N; ++y) {
        if (y == x || !inA[y]) continue;
        int z1 = 2 * y - x;
        if (z1 >= 0 && z1 < N && inA[z1]) return 1;
        int z2 = 2 * x - y;
        if (z2 >= 0 && z2 < N && inA[z2]) return 1;
        if (((x + y) & 1) == 0) {
            int zm = (x + y) / 2;
            if (inA[zm]) return 1;
        }
    }
    return 0;
}

static int greedy_trial(int is_f3, int N, RngSrc *r) {
    int perm[64];
    for (int i = 0; i < N; ++i) perm[i] = i;
    for (int i = N - 1; i > 0; --i) {
        int j = (int)(rng_next(r) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint8_t inA[64] = {0};
    int card = 0;
    for (int i = 0; i < N; ++i) {
        int x = perm[i];
        int bad = is_f3 ? forms_f3_3_line(inA, x) : forms_int_3ap(N, inA, x);
        if (!bad) { inA[x] = 1; ++card; }
    }
    return card;
}

static void run_rct(const char *name, int is_f3, int N, int trials, qrng_ctx *qctx) {
    RngSrc rq = {1, qctx, 0}, rp = {0, NULL, 0x9876543210fedcbaULL + (uint64_t)N * 131ULL};
    double sq = 0.0, sq2 = 0.0, sp = 0.0, sp2 = 0.0;
    int bq = 0, bp = 0;
    for (int i = 0; i < trials; ++i) {
        int cq = greedy_trial(is_f3, N, &rq);
        int cp = greedy_trial(is_f3, N, &rp);
        sq += cq; sq2 += (double)cq * cq; if (cq > bq) bq = cq;
        sp += cp; sp2 += (double)cp * cp; if (cp > bp) bp = cp;
    }
    double mq = sq / trials, mp = sp / trials;
    double vq = (sq2 - sq * sq / trials) / (trials - 1);
    double vp = (sp2 - sp * sp / trials) / (trials - 1);
    double se = sqrt((vq + vp) / trials);
    double z = (se > 1e-12) ? (mq - mp) / se : 0.0;
    printf("RCT_%-10s (n=%d): QRNG mean=%.3f sd=%.3f best=%d | SplitMix64 mean=%.3f sd=%.3f best=%d | Welch_z=%.3f (honest null expectation)\n",
           name, trials, mq, sqrt(vq), bq, mp, sqrt(vp), bp, z);
}

int main(void) {
    printf("=== QUARANTINED PART 1: NATIVE MOONLAB (libquantumsim.dll) + QGTL ===\n");
    printf("hypergraph,N,mode,edges,alpha3,deg,purity,S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    if (probe_moonlab_3ap("H3_F3_2_cap", 2, 9) != 0) return 1;
    if (probe_moonlab_3ap("H3_Z5_cyc",   1, 5) != 0) return 2;
    if (probe_moonlab_3ap("H3_Z7_cyc",   1, 7) != 0) return 3;
    if (probe_moonlab_3ap("H3_Z11_cyc",  1, 11) != 0) return 4;
    if (probe_moonlab_3ap("H3_int_9",    0, 9) != 0) return 5;
    if (probe_moonlab_3ap("H3_int_12",   0, 12) != 0) return 6;
    if (probe_moonlab_3ap("H3_int_13",   0, 13) != 0) return 7;

    printf("\n=== QUARANTINED PART 2: PRE-REGISTERED 50v50 QUANTUM_RNG vs SPLITMIX64 RCT ===\n");
    qrng_ctx *qctx = NULL;
    uint8_t seed[32] = {0x13,0x50,0x49,0x17,0x10,0x03,0x27,0x09,0xaa,0xbb,0xcc,0xdd,0x11,0x22,0x33,0x44,
                        0x55,0x66,0x77,0x88,0x99,0x00,0xfe,0xdc,0xba,0x98,0x76,0x54,0x32,0x10,0xab,0xcd};
    if (qrng_init(&qctx, seed, sizeof(seed)) != QRNG_SUCCESS) return 8;
    run_rct("F3_3_cap", 1, 27, 50, qctx);
    run_rct("H3_int_50", 0, 50, 50, qctx);
    qrng_free(qctx);
    printf("MOONLAB_QGTL_QRNG_HIERARCHY_ALL_PASS\n");
    return 0;
}
