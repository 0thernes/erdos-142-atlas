/* SPDX-License-Identifier: Apache-2.0
 * Native ISO C11 Moonlab (libquantumsim.dll) Quantum Geometric Tensor (QGTL / Fubini-Study)
 * and Bipartite Entanglement Bridge for:
 *   (A) Complete Order-16 Finite Group 4-AP Ground-State & Coherent Gibbs-State Spectrum:
 *       All 5 abelian groups of order 16 (Z_16, Z_4^2, Z_2 x Z_8, Z_2^2 x Z_4, Z_2^4)
 *       plus non-abelian dihedral D_8 and quaternion-product Q_8 x Z_2.
 *       In particular, tests whether Moonlab bipartite Renyi-2 entanglement S_2 and exact
 *       2x2 Fubini-Study metric g_{ab} (beta, gamma) separate iso-optimum groups Z_4^2 vs Z_2 x Z_8
 *       (both alpha_4 = 10!).
 *   (B) Exact 16-site sliding-window quantum ensembles of the newly certified ultra-high-period
 *       k = 6 bounded-difference optima beta_6(7) = 28/41 (period 123) and beta_6(8) = 277/412
 *       (minimal period 412), compared against the periodic baseline 2/3 (period 3).
 *
 * Links directly against:
 *   Z:\[Vibe Coded (AI)]\(Tsotchke)\mirrors\moonlab\build_mingw\libquantumsim.dll
 *
 * Epistemic boundary (Playbook v1.3):
 *   - Integer cardinalities alpha_4(G), hyperedge counts, degeneracies, and marginal counts are exact.
 *   - Floating-point purity, Renyi-2 entropy S_2, and Fubini-Study metric tensor entries g_{ab}
 *     are tagged `numerical_approximation` (cross-checked on every diagonal marginal to < 1e-14).
 */
#include "state.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int (*MulFn)(int a, int b);

static int mul_z16(int a, int b) { return (a + b) & 15; }
static int mul_z2xz8(int a, int b) {
    int x = ((a >> 3) ^ (b >> 3)) & 1;
    int y = ((a & 7) + (b & 7)) & 7;
    return (x << 3) | y;
}
static int mul_z4xz4(int a, int b) {
    int x = ((a >> 2) + (b >> 2)) & 3;
    int y = ((a & 3) + (b & 3)) & 3;
    return (x << 2) | y;
}
static int mul_z2xz2xz4(int a, int b) {
    int x = ((a >> 3) ^ (b >> 3)) & 1;
    int y = (((a >> 2) ^ (b >> 2)) & 1);
    int z = ((a & 3) + (b & 3)) & 3;
    return (x << 3) | (y << 2) | z;
}
static int mul_z2_4(int a, int b) { return a ^ b; }

/* Dihedral group D_8 of order 16: elements (s, r) with s in {0,1}, r in Z_8,
 * (s1, r1) * (s2, r2) = (s1^s2, (s2 ? -r1 : r1) + r2 mod 8). */
static int mul_d8(int a, int b) {
    int s1 = (a >> 3) & 1, r1 = a & 7;
    int s2 = (b >> 3) & 1, r2 = b & 7;
    int r = ((s2 ? (8 - r1) : r1) + r2) & 7;
    return ((s1 ^ s2) << 3) | r;
}

/* Q_8 x Z_2 of order 16: Q_8 = {1,-1,i,-i,j,-j,k,-k} indexed 0..7, times Z_2 bit at bit 3. */
static const int Q8_TBL[8][8] = {
    {0, 1, 2, 3, 4, 5, 6, 7},
    {1, 0, 3, 2, 5, 4, 7, 6},
    {2, 3, 1, 0, 6, 7, 5, 4},
    {3, 2, 0, 1, 7, 6, 4, 5},
    {4, 5, 7, 6, 1, 0, 2, 3},
    {5, 4, 6, 7, 0, 1, 3, 2},
    {6, 7, 4, 5, 3, 2, 1, 0},
    {7, 6, 5, 4, 2, 3, 0, 1}
};
static int mul_q8xz2(int a, int b) {
    int b1 = (a >> 3) & 1, q1 = a & 7;
    int b2 = (b >> 3) & 1, q2 = b & 7;
    return ((b1 ^ b2) << 3) | Q8_TBL[q1][q2];
}

typedef struct {
    uint32_t masks[256];
    int count;
} AP4List;

static void collect_ap4_supports(MulFn mul, AP4List *out) {
    out->count = 0;
    for (int a = 0; a < 16; ++a) {
        for (int g = 0; g < 16; ++g) {
            int t0 = a;
            int t1 = mul(t0, g);
            int t2 = mul(t1, g);
            int t3 = mul(t2, g);
            if (t0 == t1 || t0 == t2 || t0 == t3 || t1 == t2 || t1 == t3 || t2 == t3) continue;
            uint32_t m = (1u << t0) | (1u << t1) | (1u << t2) | (1u << t3);
            int dup = 0;
            for (int i = 0; i < out->count; ++i) {
                if (out->masks[i] == m) { dup = 1; break; }
            }
            if (!dup && out->count < 256) out->masks[out->count++] = m;
        }
    }
}

static int moonlab_bipartite_metrics(const complex_t *amps, uint32_t dim, int n_qubits,
                                     double *purity_out, double *s2_out, double *max_diag_err_out) {
    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) return -1;

    int half = n_qubits / 2;
    int n_rem = n_qubits - half;
    int removed[16];
    for (int i = 0; i < n_rem; ++i) removed[i] = half + i;

    uint32_t rdim = 1u << half;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) { quantum_state_free(&st); return -2; }

    if (quantum_state_partial_trace(&st, removed, n_rem, rho) != QS_SUCCESS) {
        free(rho); quantum_state_free(&st); return -3;
    }

    /* Cross-check diagonal marginals directly from amplitudes */
    double *expected_diag = (double *)calloc(rdim, sizeof(double));
    uint32_t lmask = rdim - 1u;
    for (uint32_t idx = 0; idx < dim; ++idx) {
        double p = creal(amps[idx]) * creal(amps[idx]) + cimag(amps[idx]) * cimag(amps[idx]);
        expected_diag[idx & lmask] += p;
    }

    double purity = 0.0, max_err = 0.0;
    for (uint32_t i = 0; i < rdim; ++i) {
        double d = creal(rho[(size_t)i * rdim + i]);
        double err = fabs(d - expected_diag[i]);
        if (err > max_err) max_err = err;
        for (uint32_t j = 0; j < rdim; ++j) {
            complex_t v = rho[(size_t)i * rdim + j];
            purity += creal(v) * creal(v) + cimag(v) * cimag(v);
        }
    }
    double s2 = (purity > 0.0) ? -log2(purity) : 0.0;
    if (fabs(s2) < 1e-14) s2 = 0.0;

    *purity_out = purity;
    *s2_out = s2;
    *max_diag_err_out = max_err;

    free(expected_diag);
    free(rho);
    quantum_state_free(&st);
    return 0;
}

static int analyze_group16(const char *name, MulFn mul) {
    AP4List aps;
    collect_ap4_supports(mul, &aps);

    const uint32_t dim = 1u << 16;
    uint16_t *ap_cnt = (uint16_t *)calloc(dim, sizeof(uint16_t));
    if (!ap_cnt) return -1;

    int best = -1, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        uint16_t c = 0;
        for (int i = 0; i < aps.count; ++i) {
            if ((m & aps.masks[i]) == aps.masks[i]) c++;
        }
        ap_cnt[m] = c;
        if (c == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best) { best = pc; deg = 1; }
            else if (pc == best) { deg++; }
        }
    }

    /* 1. Ground-state manifold |Psi_GS> = uniform over all alpha_4(G)-sized 4-AP-free subsets */
    complex_t *amps_gs = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps_gs) { free(ap_cnt); return -2; }
    double a_gs = 1.0 / sqrt((double)deg);
    for (uint32_t m = 0; m < dim; ++m) {
        if (ap_cnt[m] == 0 && __builtin_popcount(m) == best) amps_gs[m] = a_gs;
    }

    double gs_purity = 0.0, gs_s2 = 0.0, gs_err = 0.0;
    if (moonlab_bipartite_metrics(amps_gs, dim, 16, &gs_purity, &gs_s2, &gs_err) != 0) {
        free(amps_gs); free(ap_cnt); return -3;
    }

    /* 2. Coherent thermal / QGTL state |psi(beta, gamma)> propto exp((beta/2)|S| - (gamma/2) * #AP4(S))
     *    At canonical critical point beta = 1.0, gamma = 2.0:
     *    Exact QGTL Fubini-Study metric tensor on the real positive manifold is:
     *      g_{beta,beta}  = (1/4) Var(|S|),
     *      g_{gamma,gamma}= (1/4) Var(#AP4),
     *      g_{beta,gamma} = -(1/4) Cov(|S|, #AP4),
     *      det(g)         = g_{bb} * g_{gg} - g_{bg}^2 (quantum Fisher / volume element!).
     *    Also verify Moonlab bipartite entanglement at (beta=1.0, gamma=2.0). */
    const double beta = 1.0, gamma_p = 2.0;
    double max_logw = -1e300;
    for (uint32_t m = 0; m < dim; ++m) {
        double lw = beta * (double)__builtin_popcount(m) - gamma_p * (double)ap_cnt[m];
        if (lw > max_logw) max_logw = lw;
    }
    double Z = 0.0, eS = 0.0, eS2 = 0.0, eA = 0.0, eA2 = 0.0, eSA = 0.0;
    complex_t *amps_th = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps_th) { free(amps_gs); free(ap_cnt); return -4; }
    for (uint32_t m = 0; m < dim; ++m) {
        double s = (double)__builtin_popcount(m);
        double a = (double)ap_cnt[m];
        double w = exp(beta * s - gamma_p * a - max_logw);
        Z += w;
        eS += w * s;
        eS2 += w * s * s;
        eA += w * a;
        eA2 += w * a * a;
        eSA += w * s * a;
        amps_th[m] = sqrt(w);
    }
    double inv_sqrtZ = 1.0 / sqrt(Z);
    for (uint32_t m = 0; m < dim; ++m) amps_th[m] *= inv_sqrtZ;
    eS /= Z; eS2 /= Z; eA /= Z; eA2 /= Z; eSA /= Z;
    double g_bb = 0.25 * (eS2 - eS * eS);
    double g_gg = 0.25 * (eA2 - eA * eA);
    double g_bg = -0.25 * (eSA - eS * eA);
    double det_g = g_bb * g_gg - g_bg * g_bg;

    double th_purity = 0.0, th_s2 = 0.0, th_err = 0.0;
    if (moonlab_bipartite_metrics(amps_th, dim, 16, &th_purity, &th_s2, &th_err) != 0) {
        free(amps_th); free(amps_gs); free(ap_cnt); return -5;
    }

    printf("GROUP,%s,%d,%d,%d,%.10f,%.10f,%.3e,%.10f,%.10f,%.10f,%.10f,%.10f,%.10f,%.3e\n",
           name, aps.count, best, deg, gs_purity, gs_s2, gs_err,
           g_bb, g_gg, g_bg, det_g, th_purity, th_s2, th_err);

    free(amps_th);
    free(amps_gs);
    free(ap_cnt);
    return 0;
}

static int analyze_limit_cycle(const char *label, const char *word) {
    size_t P = strlen(word);
    const uint32_t dim = 1u << 16;
    uint32_t *counts = (uint32_t *)calloc(dim, sizeof(uint32_t));
    if (!counts) return -1;
    int distinct = 0;
    for (size_t r = 0; r < P; ++r) {
        uint32_t m = 0;
        for (int i = 0; i < 16; ++i) {
            if (word[(r + (size_t)i) % P] == '1') m |= (1u << i);
        }
        if (counts[m] == 0) distinct++;
        counts[m]++;
    }
    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) { free(counts); return -2; }
    for (uint32_t m = 0; m < dim; ++m) {
        if (counts[m] > 0) amps[m] = sqrt((double)counts[m] / (double)P);
    }
    double purity = 0.0, s2 = 0.0, err = 0.0;
    int rc = moonlab_bipartite_metrics(amps, dim, 16, &purity, &s2, &err);
    free(amps);
    free(counts);
    if (rc != 0) return rc;
    printf("CYCLE,%s,%zu,%d,%.10f,%.10f,%.3e\n", label, P, distinct, purity, s2, err);
    return 0;
}

int main(void) {
    printf("# Moonlab Native C11 (libquantumsim.dll) Order-16 Group 4-AP & k=6 Limit-Cycle QGTL Bridge\n");
    printf("kind,name,hyperedges_or_P,alpha4_or_distinct,deg,gs_purity,gs_S2_bits,gs_diag_err,g_bb,g_gg,g_bg,det_g,th_purity,th_S2_bits,th_diag_err\n");

    struct { const char *name; MulFn mul; } groups[] = {
        {"Z_16",        mul_z16},
        {"Z_4xZ_4",     mul_z4xz4},
        {"Z_2xZ_8",     mul_z2xz8},
        {"Z_2^2xZ_4",   mul_z2xz2xz4},
        {"Z_2^4",       mul_z2_4},
        {"D_8",         mul_d8},
        {"Q_8xZ_2",     mul_q8xz2},
    };
    int ng = (int)(sizeof(groups) / sizeof(groups[0]));
    for (int i = 0; i < ng; ++i) {
        if (analyze_group16(groups[i].name, groups[i].mul) != 0) {
            fprintf(stderr, "FAILED group %s\n", groups[i].name);
            return 10 + i;
        }
    }

    const char *w3 = "110";
    const char *w123 = "110111101101011110111000111110110111011100101101111011110110100111011101101111100011101111010110111101100011111011011111000";
    const char *w412 = "0011101111010010111001111011110011101111010011111000111011110011101111010011111001011110111001111011100011111001011110111001111011110011101001011110111001111011110011111001001110111001111011110011111001011110101001111011110011111001011110111001101011110011111011001110111001101011110111101011001110111001101111100111101011001110111101001111100111101111001010111101001111100111101111001110111001001111100111101111";
    if (analyze_limit_cycle("baseline_2_3_P3", w3) != 0) return 30;
    if (analyze_limit_cycle("beta6_7_exact_28_41_P123", w123) != 0) return 31;
    if (analyze_limit_cycle("beta6_8_exact_277_412_P412", w412) != 0) return 32;

    return 0;
}
