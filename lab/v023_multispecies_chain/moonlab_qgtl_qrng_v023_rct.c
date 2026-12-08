/* SPDX-License-Identifier: Apache-2.0
 * Native C11 Tsotchke Quantum Bridge for Erdős #142 Atlas v0.23.0 (STRICTLY QUARANTINED in lab/v023_multispecies_chain/):
 * Links BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG (`quantum_rng.o`),
 * plus exact QGTL Fubini-Study susceptibility:
 *   Part 1 (Moonlab `quantum_state_partial_trace` + QGTL on v0.23.0 Sub-Krawtchouk Hypergraphs):
 *     - Cap(F_3^2) (9 qubits, 512 amplitudes, 12 affine lines)
 *     - H_3(16)    (16 qubits, 65,536 amplitudes, 56 3-AP edges)
 *     - H_4(16)    (16 qubits, 65,536 amplitudes, 32 4-AP edges)
 *     - H_5(16)    (16 qubits, 65,536 amplitudes, 21 5-AP edges)
 *     Computes exact bipartite reduced density matrix via Moonlab `quantum_state_partial_trace`,
 *     trace, purity, Renyi-2 entropy S_2, exact combinatorial marginal error (< 1e-14), and QGTL peak g_{beta,beta}.
 *   Part 2 (Pre-Registered Honest Null RCT: `tsotchke/quantum_rng` vs SplitMix64 on k=9, D=8 Period-27 Search):
 *     80 paired trials with zero quantum-advantage hype, verifying exhaustive 9-AP-freeness for d=1..8
 *     and exact first_ap = 9 on the discovered 22/27 periodic witness.
 *
 * Epistemic Quarantine: Pure-math Paper 13 and all Lean 4 proofs contain ZERO references to this bridge.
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
} HyperQ;

static void add_unique_edge(HyperQ *h, uint16_t m) {
    for (int i = 0; i < h->n_edges; ++i)
        if (h->edges[i] == m) return;
    h->edges[h->n_edges++] = m;
}

static void init_cap_f3_2(HyperQ *h) {
    h->name = "Cap(F_3^2)";
    h->order = 9;
    h->n_edges = 0;
    for (int a = 0; a < 9; ++a) {
        int ax = a / 3, ay = a % 3;
        for (int b = a + 1; b < 9; ++b) {
            int bx = b / 3, by = b % 3;
            int cx = (6 - ax - bx) % 3, cy = (6 - ay - by) % 3;
            int c = 3 * cx + cy;
            uint16_t m = (uint16_t)((1u << a) | (1u << b) | (1u << c));
            add_unique_edge(h, m);
        }
    }
}

static void init_hk_interval(HyperQ *h, const char *name, int k, int N) {
    h->name = name;
    h->order = N;
    h->n_edges = 0;
    for (int a = 0; a < N; ++a) {
        for (int d = 1; a + (k - 1) * d < N; ++d) {
            uint16_t m = 0;
            for (int j = 0; j < k; ++j) m |= (uint16_t)(1u << (a + j * d));
            add_unique_edge(h, m);
        }
    }
}

static int run_moonlab_hyper(const HyperQ *h) {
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

    int keep = h->order / 2;
    int n_rem = h->order - keep;
    int removed[16];
    for (int i = 0; i < n_rem; ++i) removed[i] = keep + i;

    uint32_t rdim = 1u << keep;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 13;
    if (quantum_state_partial_trace(&st, removed, n_rem, rho) != QS_SUCCESS) return 14;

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

/* Greedy hitting-set search on Z/27Z for k=9, D=8 (pre-registered QRNG vs SplitMix64 honest null RCT) */
static int verify_k9_mod27(const uint8_t w[27], int D) {
    for (int d = 1; d <= D; ++d) {
        for (int a = 0; a < 27; ++a) {
            int ok = 1;
            for (int j = 0; j < 9; ++j)
                if (!w[(a + j * d) % 27]) { ok = 0; break; }
            if (ok) return d;
        }
    }
    return 0;
}

static int greedy_k9_mod27(int use_qrng, qrng_ctx *qrng, uint8_t out_w[27]) {
    uint8_t w[27];
    for (int i = 0; i < 27; ++i) w[i] = 1;
    int ap_idx[216][9];
    int n_ap = 0;
    for (int d = 1; d <= 8; ++d) {
        for (int a = 0; a < 27; ++a) {
            for (int j = 0; j < 9; ++j) ap_idx[n_ap][j] = (a + j * d) % 27;
            n_ap++;
        }
    }
    int zcnt[216] = {0};
    int uncov = n_ap;
    int z0 = (int)((use_qrng ? qrng_uint64(qrng) : sm64_next()) % 27ULL);
    w[z0] = 0;
    for (int i = 0; i < n_ap; ++i) {
        for (int j = 0; j < 9; ++j) {
            if (ap_idx[i][j] == z0) {
                if (zcnt[i] == 0) uncov--;
                zcnt[i]++;
                break;
            }
        }
    }
    while (uncov > 0) {
        int best_v = -1, best_g = -1, ties = 0;
        for (int v = 0; v < 27; ++v) {
            if (!w[v]) continue;
            int g = 0;
            for (int i = 0; i < n_ap; ++i) {
                if (zcnt[i] != 0) continue;
                for (int j = 0; j < 9; ++j) if (ap_idx[i][j] == v) { g++; break; }
            }
            if (g > best_g) { best_g = g; best_v = v; ties = 1; }
            else if (g == best_g) {
                ties++;
                uint64_t r = use_qrng ? qrng_uint64(qrng) : sm64_next();
                if ((int)(r % (uint64_t)ties) == 0) best_v = v;
            }
        }
        if (best_v < 0) break;
        w[best_v] = 0;
        for (int i = 0; i < n_ap; ++i) {
            for (int j = 0; j < 9; ++j) {
                if (ap_idx[i][j] == best_v) {
                    if (zcnt[i] == 0) uncov--;
                    zcnt[i]++;
                    break;
                }
            }
        }
    }
    int ones = 0;
    for (int i = 0; i < 27; ++i) ones += w[i];
    if (out_w) memcpy(out_w, w, 27);
    return ones;
}

int main(void) {
    printf("=== PART 1: MOONLAB (libquantumsim.dll) + QGTL ON v0.23.0 SUB-KRAWTCHOUK HYPERGRAPHS ===\n");
    printf("system    ,N ,edges,alpha,deg ,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");
    HyperQ h;
    init_cap_f3_2(&h);                  if (run_moonlab_hyper(&h) != 0) return 1;
    init_hk_interval(&h, "H_3(16)", 3, 16); if (run_moonlab_hyper(&h) != 0) return 2;
    init_hk_interval(&h, "H_4(16)", 4, 16); if (run_moonlab_hyper(&h) != 0) return 3;
    init_hk_interval(&h, "H_5(16)", 5, 16); if (run_moonlab_hyper(&h) != 0) return 4;

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 HONEST NULL RCT (k=9, D=8, Z/27Z) ===\n");
    qrng_ctx *qrng = NULL;
    if (qrng_init(&qrng, NULL, 0) != QRNG_SUCCESS) { fprintf(stderr, "qrng init failed\n"); return 5; }
    const int T = 80;
    double q_sum = 0, q_sq = 0, p_sum = 0, p_sq = 0;
    int q_best = 0, p_best = 0;
    uint8_t best_w[27] = {0}, cur[27];
    for (int t = 0; t < T; ++t) {
        int vq = greedy_k9_mod27(1, qrng, cur);
        q_sum += vq; q_sq += (double)vq * vq;
        if (vq > q_best) { q_best = vq; if (vq >= p_best) memcpy(best_w, cur, 27); }
        int vp = greedy_k9_mod27(0, NULL, cur);
        p_sum += vp; p_sq += (double)vp * vp;
        if (vp > p_best) { p_best = vp; if (vp >= q_best) memcpy(best_w, cur, 27); }
    }
    qrng_free(qrng);
    double qm = q_sum / T, qsd = sqrt(fabs(q_sq / T - qm * qm));
    double pm = p_sum / T, psd = sqrt(fabs(p_sq / T - pm * pm));
    int overall = q_best > p_best ? q_best : p_best;
    int bad_d = verify_k9_mod27(best_w, 8);
    int fap = verify_k9_mod27(best_w, 27);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d/27\n", T, qm, qsd, q_best);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d/27\n", T, pm, psd, p_best);
    printf("BEST_MOD27_WEIGHT=%d/27 D8_VALID=%s FIRST_AP=%d (honest null RCT: zero quantum-advantage claim)\n",
           overall, bad_d == 0 ? "TRUE" : "FALSE", fap);
    if (bad_d != 0 || overall < 22) return 6;
    printf("MOONLAB_QGTL_QRNG_V023_ALL_PASS\n");
    return 0;
}
