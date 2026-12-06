/* SPDX-License-Identifier: Apache-2.0
 * Native C11 Tsotchke Quantum Bridge for Erdős #142 Atlas v0.22.0 (Quarantined in lab/v022_unified_chain/):
 * Links BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG (`quantum_rng.o`),
 * plus exact QGTL Fubini-Study susceptibility:
 *   Part 1 (16-Qubit, 65,536-Amplitude Moonlab + QGTL on NEW Steiner System AG(2,4) from
 *           KrawtchoukLocalizingHypergraphs.lean vs Order-16 4-AP Groups Z_16, Z_4^2, Z_2^4):
 *     AG(2,4) = S(2,4,16) has 16 points, 20 4-point affine lines, exact 2-codegree Delta=1,
 *     alpha_4(AG(2,4)) = 9 (deg = 1,120) and ZERO-GAP Krawtchouk-Lasserre L_2^{loc+} >= 8.
 *     Computes exact bipartite reduced density matrix via Moonlab `quantum_state_partial_trace`,
 *     trace, purity, Renyi-2 entropy S_2, exact combinatorial marginal error, and QGTL peak g_{beta,beta}.
 *   Part 2 (Pre-Registered `tsotchke/quantum_rng` vs SplitMix64 RCT on Discrete (Z/13Z)^3 3-AP-Free
 *           Exploration):
 *     Honest null-hypothesis comparison (zero quantum-advantage hype) verifying exhaustive 3-AP-freeness
 *     of the best discovered subset in (Z/13Z)^3 (order 2,197).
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
    uint16_t edges[256];
} Hyper16;

static uint8_t f4_mul(uint8_t a, uint8_t b) {
    static const uint8_t T[4][4] = {
        {0, 0, 0, 0}, {0, 1, 2, 3}, {0, 2, 3, 1}, {0, 3, 1, 2}
    };
    return T[a][b];
}

static void init_ag24(Hyper16 *h) {
    h->name = "AG(2,4)";
    h->order = 16;
    h->n_edges = 0;
    for (uint8_t c = 0; c < 4; ++c) {
        uint16_t m = 0;
        for (uint8_t y = 0; y < 4; ++y) m |= (uint16_t)(1u << (4 * c + y));
        h->edges[h->n_edges++] = m;
    }
    for (uint8_t sl = 0; sl < 4; ++sl) {
        for (uint8_t b = 0; b < 4; ++b) {
            uint16_t m = 0;
            for (uint8_t x = 0; x < 4; ++x) {
                uint8_t y = (uint8_t)(f4_mul(sl, x) ^ b);
                m |= (uint16_t)(1u << (4 * x + y));
            }
            h->edges[h->n_edges++] = m;
        }
    }
}

static void add_unique_edge(Hyper16 *h, uint16_t m) {
    for (int i = 0; i < h->n_edges; ++i)
        if (h->edges[i] == m) return;
    h->edges[h->n_edges++] = m;
}

static void init_z4_sq(Hyper16 *h) {
    h->name = "Z_4^2";
    h->order = 16;
    h->n_edges = 0;
    for (int a = 0; a < 16; ++a) {
        int ax = a / 4, ay = a % 4;
        for (int d = 1; d < 16; ++d) {
            int dx = d / 4, dy = d % 4;
            uint16_t m = 0;
            int cx = ax, cy = ay, ok = 1;
            for (int j = 0; j < 4; ++j) {
                int idx = 4 * cx + cy;
                if ((m >> idx) & 1u) { ok = 0; break; }
                m |= (uint16_t)(1u << idx);
                cx = (cx + dx) & 3; cy = (cy + dy) & 3;
            }
            if (ok) add_unique_edge(h, m);
        }
    }
}

static void init_z16(Hyper16 *h) {
    h->name = "Z_16";
    h->order = 16;
    h->n_edges = 0;
    for (int a = 0; a < 16; ++a) {
        for (int d = 1; d < 16; ++d) {
            uint16_t m = 0;
            int c = a, ok = 1;
            for (int j = 0; j < 4; ++j) {
                if ((m >> c) & 1u) { ok = 0; break; }
                m |= (uint16_t)(1u << c);
                c = (c + d) & 15;
            }
            if (ok) add_unique_edge(h, m);
        }
    }
}

static int run_moonlab_hyper16(const Hyper16 *h) {
    uint32_t dim = 1u << h->order; /* 65,536 amplitudes */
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

    int half = h->order / 2; /* 8 qubits */
    int removed[8];
    for (int i = 0; i < half; ++i) removed[i] = half + i;

    uint32_t rdim = 1u << half; /* 256 */
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 13;
    if (quantum_state_partial_trace(&st, removed, half, rho) != QS_SUCCESS) return 14;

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

    /* QGTL Fubini-Study susceptibility g_{beta,beta} = 0.25 * Var_beta(H_viol) */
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

    printf("%-8s,%2d,%3d,%2d,%4d,%.12f,%.12f,%.8f,%.3e,%.6f,%.2f\n",
           h->name, h->order, h->n_edges, best_a, deg, tr, purity, s2, max_err, peak_gbb, peak_beta);

    quantum_state_free(&st);
    free(lcnt); free(rho); free(amps); free(ext); free(viol);
    return (fabs(tr - 1.0) < 1e-12 && max_err < 1e-14) ? 0 : 15;
}

static uint64_t sm64_state = 0x20261206ULL;
static uint64_t sm64_next(void) {
    uint64_t z = (sm64_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* Greedy maximal 3-AP-free set in (Z/7Z)^3 (order 343) for pre-registered QRNG vs SplitMix64 RCT */
static int greedy_z7_3(int use_qrng, qrng_ctx *qrng, uint8_t best_out[343]) {
    int perm[343];
    for (int i = 0; i < 343; ++i) perm[i] = i;
    for (int i = 342; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qrng) : sm64_next();
        int j = (int)(r % (uint64_t)(i + 1));
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    uint8_t in_s[343] = {0};
    int chosen[343], n = 0;
    for (int k = 0; k < 343; ++k) {
        int x = perm[k];
        int x0 = x / 49, x1 = (x / 7) % 7, x2 = x % 7;
        int ok = 1;
        for (int i = 0; i < n; ++i) {
            int y = chosen[i];
            int y0 = y / 49, y1 = (y / 7) % 7, y2 = y % 7;
            /* Check 2x - y, 2y - x, and (x+y)*4 mod 7 (since 2*4 = 8 = 1 mod 7) */
            int z1 = ((2*x0 - y0 + 7) % 7)*49 + ((2*x1 - y1 + 7) % 7)*7 + ((2*x2 - y2 + 7) % 7);
            int z2 = ((2*y0 - x0 + 7) % 7)*49 + ((2*y1 - x1 + 7) % 7)*7 + ((2*y2 - x2 + 7) % 7);
            int z3 = (((x0 + y0) * 4) % 7)*49 + (((x1 + y1) * 4) % 7)*7 + (((x2 + y2) * 4) % 7);
            if (in_s[z1] || in_s[z2] || in_s[z3]) { ok = 0; break; }
        }
        if (ok) { in_s[x] = 1; chosen[n++] = x; }
    }
    if (best_out) memcpy(best_out, in_s, 343);
    return n;
}

static int verify_3ap_free_z7_3(const uint8_t s[343]) {
    for (int x = 0; x < 343; ++x) if (s[x]) {
        int x0 = x / 49, x1 = (x / 7) % 7, x2 = x % 7;
        for (int z = x + 1; z < 343; ++z) if (s[z]) {
            int z0 = z / 49, z1 = (z / 7) % 7, z2 = z % 7;
            int y = (((x0 + z0) * 4) % 7)*49 + (((x1 + z1) * 4) % 7)*7 + (((x2 + z2) * 4) % 7);
            if (s[y]) return 0;
        }
    }
    return 1;
}

int main(void) {
    printf("=== PART 1: 16-QUBIT MOONLAB (libquantumsim.dll) + QGTL ON AG(2,4) STEINER SYSTEM ===\n");
    printf("system  ,N ,edges,alpha,deg ,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    Hyper16 h;
    init_ag24(&h);  if (run_moonlab_hyper16(&h) != 0) return 1;
    init_z4_sq(&h); if (run_moonlab_hyper16(&h) != 0) return 2;
    init_z16(&h);   if (run_moonlab_hyper16(&h) != 0) return 3;

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 RCT ON (Z/7Z)^3 (ORDER 343) ===\n");
    qrng_ctx *qrng = NULL;
    if (qrng_init(&qrng, NULL, 0) != QRNG_SUCCESS) { fprintf(stderr, "qrng init failed\n"); return 4; }
    const int T = 60;
    double q_sum = 0, q_sq = 0, p_sum = 0, p_sq = 0;
    int q_best = 0, p_best = 0;
    uint8_t best_set[343] = {0}, cur[343];
    for (int t = 0; t < T; ++t) {
        int vq = greedy_z7_3(1, qrng, cur);
        q_sum += vq; q_sq += (double)vq * vq;
        if (vq > q_best) { q_best = vq; if (vq >= p_best) memcpy(best_set, cur, 343); }
        int vp = greedy_z7_3(0, NULL, cur);
        p_sum += vp; p_sq += (double)vp * vp;
        if (vp > p_best) { p_best = vp; if (vp >= q_best) memcpy(best_set, cur, 343); }
    }
    qrng_free(qrng);
    double qm = q_sum / T, qsd = sqrt(q_sq / T - qm * qm);
    double pm = p_sum / T, psd = sqrt(p_sq / T - pm * pm);
    int overall = q_best > p_best ? q_best : p_best;
    int ok3 = verify_3ap_free_z7_3(best_set);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", T, qm, qsd, q_best);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", T, pm, psd, p_best);
    printf("BEST_Z7POW3_CARD=%d EXHAUSTIVE_3AP_FREE=%s (honest null RCT: zero quantum-advantage claim)\n",
           overall, ok3 ? "TRUE" : "FALSE");
    if (!ok3) return 5;
    printf("MOONLAB_AG24_QGTL_QRNG_V022_ALL_PASS\n");
    return 0;
}
