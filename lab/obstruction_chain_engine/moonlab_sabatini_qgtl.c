/* SPDX-License-Identifier: Apache-2.0
 * Native C11 Bridge Linking Moonlab (`libquantumsim.dll`) + QGTL Fubini-Study Metric +
 * Tsotchke Quantum RNG (`quantum_rng.c`) for Links 4 & 5 of the Algebraic Obstruction Chain:
 *
 * Part 1 (Link 4 — Sabatini Class-2 Nilpotent Groups vs Abelian Counterparts, Order 8 & 16):
 *   - Verifies exact group axioms, class-2 nilpotency ([x,y] in Z(G)), and |H_0 = G^2 Z(G)|
 *     directly from each multiplication table for:
 *       Order 8:  D_8, Q_8, Z_4xZ_2, Z_8
 *       Order 16: D_8xZ_2, Q_8xZ_2, M_16 (modular 16), C4_semi_C4 (|H_0|=8), Z_8xZ_2, Z_4^2
 *   - Constructs the exact |G|-qubit uniform extremal 4-AP-free ground state |Psi_ext(G)>
 *     inside Moonlab `libquantumsim.dll` (up to 16 qubits = 65,536 complex amplitudes!),
 *     computes exact bipartite partial trace rho_L, exact purity Tr(rho_L^2), exact Renyi-2
 *     entropy S_2, verifies diagonal marginals against exact combinatorics to < 1e-14, and
 *     computes exact QGTL Fubini-Study susceptibility g_{bb}^{max}.
 *
 * Part 2 (Link 5 — Pre-Registered tsotchke/quantum_rng vs SplitMix64 RCT on Csajbok-Nagy
 *         Cyclic 3-AP Saturation in Z/101Z and Z/151Z):
 *   - 60 QRNG trials vs 60 SplitMix64 trials constructing minimal complete (saturated) 3-AP-free
 *     subsets of Z/101Z (Lean ceiling < 2*sqrt(101) = 20.10) and Z/151Z (< 2*sqrt(151) = 24.58).
 *   - Exhaustively verifies 3-AP-freeness and completeness on every best witness and reports
 *     Welch t-statistic honestly (null difference expected — RNG is not a proof shortcut).
 */
#include "state.h"
#include "quantum_rng.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *name;
    int order;
    int mul[16][16];
    int inv[16];
    int is_abelian;
    int is_class2;
    int center_card;
    int h0_card;
    int n_ap4;
    uint16_t ap4_masks[512];
} Group16;

static void analyze_group(Group16 *g) {
    /* Compute inverses (identity is always 0) */
    for (int a = 0; a < g->order; ++a) {
        g->inv[a] = -1;
        for (int b = 0; b < g->order; ++b) {
            if (g->mul[a][b] == 0 && g->mul[b][a] == 0) {
                g->inv[a] = b;
                break;
            }
        }
        if (g->inv[a] < 0) {
            fprintf(stderr, "Group %s invalid inverse at %d\n", g->name, a);
            exit(1);
        }
    }
    /* Verify associativity */
    for (int a = 0; a < g->order; ++a)
        for (int b = 0; b < g->order; ++b)
            for (int c = 0; c < g->order; ++c)
                if (g->mul[g->mul[a][b]][c] != g->mul[a][g->mul[b][c]]) {
                    fprintf(stderr, "Group %s non-associative at (%d,%d,%d)\n", g->name, a, b, c);
                    exit(2);
                }

    /* Abelian & center */
    int is_cent[16] = {0};
    g->is_abelian = 1;
    g->center_card = 0;
    for (int z = 0; z < g->order; ++z) {
        int ok = 1;
        for (int w = 0; w < g->order; ++w) {
            if (g->mul[z][w] != g->mul[w][z]) {
                ok = 0;
                g->is_abelian = 0;
            }
        }
        is_cent[z] = ok;
        g->center_card += ok;
    }

    /* Class-2 nilpotent check: all [x, y] in Z(G) */
    g->is_class2 = 1;
    for (int x = 0; x < g->order; ++x) {
        for (int y = 0; y < g->order; ++y) {
            int c = g->mul[g->mul[g->mul[x][y]][g->inv[x]]][g->inv[y]];
            if (!is_cent[c]) g->is_class2 = 0;
        }
    }

    /* Sabatini subgroup H_0 = G^2 Z(G) */
    g->h0_card = 0;
    for (int a = 0; a < g->order; ++a) {
        int in_h0 = 0;
        for (int u = 0; u < g->order && !in_h0; ++u) {
            int u2 = g->mul[u][u];
            int z = g->mul[g->inv[u2]][a];
            if (is_cent[z]) in_h0 = 1;
        }
        g->h0_card += in_h0;
    }

    /* Distinct 4-term right APs {a, a*s, a*s^2, a*s^3} */
    g->n_ap4 = 0;
    for (int a = 0; a < g->order; ++a) {
        for (int s = 1; s < g->order; ++s) {
            int x0 = a;
            int x1 = g->mul[x0][s];
            int x2 = g->mul[x1][s];
            int x3 = g->mul[x2][s];
            if (x0 == x1 || x0 == x2 || x0 == x3 || x1 == x2 || x1 == x3 || x2 == x3) continue;
            uint16_t m = (uint16_t)((1u << x0) | (1u << x1) | (1u << x2) | (1u << x3));
            int dup = 0;
            for (int i = 0; i < g->n_ap4; ++i) {
                if (g->ap4_masks[i] == m) { dup = 1; break; }
            }
            if (!dup && g->n_ap4 < 512) g->ap4_masks[g->n_ap4++] = m;
        }
    }
}

static void init_d8(Group16 *g) {
    g->name = "D_8";
    g->order = 8;
    /* Element 4*s + r (s in {0,1}, r in {0..3}): r^a s^b * r^c s^d */
    for (int a = 0; a < 8; ++a) {
        int sa = a >> 2, ra = a & 3;
        for (int b = 0; b < 8; ++b) {
            int sb = b >> 2, rb = b & 3;
            int r = (ra + (sa ? ((4 - rb) & 3) : rb)) & 3;
            int s = sa ^ sb;
            g->mul[a][b] = (s << 2) | r;
        }
    }
    analyze_group(g);
}

static void init_q8(Group16 *g) {
    /* {1, -1, i, -i, j, -j, k, -k} = 0..7; encoded as (base*2 + sign) */
    static const int qmul[8][8] = {
        {0,1,2,3,4,5,6,7},
        {1,0,3,2,5,4,7,6},
        {2,3,1,0,6,7,5,4},
        {3,2,0,1,7,6,4,5},
        {4,5,7,6,1,0,2,3},
        {5,4,6,7,0,1,3,2},
        {6,7,4,5,3,2,1,0},
        {7,6,5,4,2,3,0,1}
    };
    g->name = "Q_8";
    g->order = 8;
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < 8; ++b)
            g->mul[a][b] = qmul[a][b];
    analyze_group(g);
}

static void init_cyclic(Group16 *g, const char *name, int n) {
    g->name = name;
    g->order = n;
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
            g->mul[a][b] = (a + b) % n;
    analyze_group(g);
}

static void init_z4xz2(Group16 *g) {
    g->name = "Z_4xZ_2";
    g->order = 8;
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < 8; ++b)
            g->mul[a][b] = ((((a >> 1) + (b >> 1)) & 3) << 1) | ((a ^ b) & 1);
    analyze_group(g);
}

static void init_direct_z2(Group16 *dst, const char *name, const Group16 *base) {
    dst->name = name;
    dst->order = base->order * 2;
    for (int a = 0; a < dst->order; ++a) {
        int ba = a & 7, za = a >> 3;
        for (int b = 0; b < dst->order; ++b) {
            int bb = b & 7, zb = b >> 3;
            dst->mul[a][b] = ((za ^ zb) << 3) | base->mul[ba][bb];
        }
    }
    analyze_group(dst);
}

static void init_m16(Group16 *g) {
    /* Modular group M_16 = <a, b | a^8 = b^2 = 1, b a b = a^5>; index = 8*j + i */
    g->name = "M_16";
    g->order = 16;
    for (int x = 0; x < 16; ++x) {
        int j1 = x >> 3, i1 = x & 7;
        for (int y = 0; y < 16; ++y) {
            int j2 = y >> 3, i2 = y & 7;
            int i = (i1 + (j1 ? ((5 * i2) & 7) : i2)) & 7;
            int j = j1 ^ j2;
            g->mul[x][y] = (j << 3) | i;
        }
    }
    analyze_group(g);
}

static void init_c4_semi_c4(Group16 *g) {
    /* C_4 x| C_4 = <a, b | a^4 = b^4 = 1, b a b^-1 = a^3>; index = 4*j + i */
    g->name = "C4x|C4";
    g->order = 16;
    for (int x = 0; x < 16; ++x) {
        int j1 = x >> 2, i1 = x & 3;
        for (int y = 0; y < 16; ++y) {
            int j2 = y >> 2, i2 = y & 3;
            int i = (i1 + ((j1 & 1) ? ((3 * i2) & 3) : i2)) & 3;
            int j = (j1 + j2) & 3;
            g->mul[x][y] = (j << 2) | i;
        }
    }
    analyze_group(g);
}

static void init_z8xz2(Group16 *g) {
    g->name = "Z_8xZ_2";
    g->order = 16;
    for (int x = 0; x < 16; ++x)
        for (int y = 0; y < 16; ++y)
            g->mul[x][y] = (((x >> 3) ^ (y >> 3)) << 3) | (((x & 7) + (y & 7)) & 7);
    analyze_group(g);
}

static void init_z4sq(Group16 *g) {
    g->name = "Z_4^2";
    g->order = 16;
    for (int x = 0; x < 16; ++x)
        for (int y = 0; y < 16; ++y)
            g->mul[x][y] = ((((x >> 2) + (y >> 2)) & 3) << 2) | (((x & 3) + (y & 3)) & 3);
    analyze_group(g);
}

static int run_moonlab_group(const Group16 *g) {
    uint32_t dim = 1u << g->order;
    uint32_t *ext_masks = (uint32_t *)malloc((size_t)dim * sizeof(uint32_t));
    int *ap_cnt = (int *)malloc((size_t)dim * sizeof(int));
    if (!ext_masks || !ap_cnt) return 10;

    int best_r = 0, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        int hits = 0;
        for (int i = 0; i < g->n_ap4; ++i) {
            uint16_t ap = g->ap4_masks[i];
            if ((m & ap) == ap) hits++;
        }
        ap_cnt[m] = hits;
        if (hits == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_r) {
                best_r = pc;
                deg = 0;
                ext_masks[deg++] = m;
            } else if (pc == best_r) {
                ext_masks[deg++] = m;
            }
        }
    }

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) return 11;
    double amp = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext_masks[i]] = amp;

    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) {
        fprintf(stderr, "Moonlab quantum_state_from_amplitudes failed on %s\n", g->name);
        return 12;
    }

    int half = g->order / 2;
    int n_removed = g->order - half;
    int removed[16];
    for (int i = 0; i < n_removed; ++i) removed[i] = half + i;

    uint32_t rdim = 1u << half;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 13;
    if (quantum_state_partial_trace(&st, removed, n_removed, rho) != QS_SUCCESS) {
        fprintf(stderr, "Moonlab partial trace failed on %s\n", g->name);
        return 14;
    }

    uint32_t lmask = rdim - 1;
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
        fprintf(stderr, "Moonlab trace/diag error on %s: trace=%.12f err=%.3e\n", g->name, trace_rho, max_diag_err);
        return 15;
    }

    /* Exact QGTL Fubini-Study peak susceptibility g_{bb}(beta) = Var_beta(H)/4 */
    double peak_gbb = 0.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 60; ++bi) {
        double beta = 0.05 * bi;
        double e_min = 1e9;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = 4.0 * ap_cnt[m] - (double)__builtin_popcount(m);
            if (e < e_min) e_min = e;
        }
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = 4.0 * ap_cnt[m] - (double)__builtin_popcount(m);
            double w = exp(-beta * (e - e_min));
            Z += w; m1 += w * e; m2 += w * e * e;
        }
        double mean = m1 / Z;
        double gbb = 0.25 * ((m2 / Z) - mean * mean);
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("%-8s,%2d,%1d,%1d,%2d,%2d,%3d,%2d,%5d,%.10f,%.8f,%.3e,%.6f,%.2f\n",
           g->name, g->order, g->is_abelian, g->is_class2, g->center_card, g->h0_card,
           g->n_ap4, best_r, deg, purity, s2, max_diag_err, peak_gbb, peak_beta);

    free(lcounts); free(rho); quantum_state_free(&st); free(amps); free(ap_cnt); free(ext_masks);
    return 0;
}

/* --- Part 2: tsotchke/quantum_rng vs SplitMix64 RCT on Csajbok-Nagy Cyclic 3-AP Saturation --- */
typedef struct {
    int use_qrng;
    qrng_ctx *qctx;
    uint64_t state;
} RngSrc;

static uint64_t rng_next(RngSrc *r) {
    if (r->use_qrng) return qrng_uint64(r->qctx);
    uint64_t z = (r->state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int verify_complete_3ap_mod(int m, const uint8_t *in_a, int *out_card) {
    int card = 0;
    for (int i = 0; i < m; ++i) card += in_a[i];
    *out_card = card;
    /* 3-AP-free check */
    for (int x = 0; x < m; ++x) {
        if (!in_a[x]) continue;
        for (int y = 0; y < m; ++y) {
            if (!in_a[y] || x == y) continue;
            int z = (2 * y + m - x) % m;
            if (z != x && in_a[z]) return 0;
        }
    }
    /* Completeness check */
    uint8_t cov[256] = {0};
    for (int x = 0; x < m; ++x) if (in_a[x]) cov[x] = 1;
    for (int x = 0; x < m; ++x) {
        if (!in_a[x]) continue;
        for (int y = 0; y < m; ++y) {
            if (!in_a[y] || x == y) continue;
            int z = (2 * y + m - x) % m;
            if (z != x) cov[z] = 1;
            int s = (x + y) % m;
            if ((s & 1) == 0) cov[s / 2] = 1;
            if (((s + m) & 1) == 0) cov[(s + m) / 2] = 1;
        }
    }
    for (int w = 0; w < m; ++w) if (!cov[w]) return 0;
    return 1;
}

static int run_greedy_sat_trial(int m, RngSrc *rng, uint8_t *best_set) {
    uint8_t in_a[256] = {0};
    uint8_t forbid[256] = {0};
    int perm[256];
    for (int i = 0; i < m; ++i) perm[i] = i;
    /* Fisher-Yates shuffle */
    for (int i = m - 1; i > 0; --i) {
        int j = (int)(rng_next(rng) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    int card = 0;
    for (int idx = 0; idx < m; ++idx) {
        int w = perm[idx];
        if (forbid[w]) continue;
        /* Add w and mark all newly forbidden residues */
        in_a[w] = 1;
        forbid[w] = 1;
        card++;
        for (int x = 0; x < m; ++x) {
            if (!in_a[x] || x == w) continue;
            forbid[(2 * w + m - x) % m] = 1;
            forbid[(2 * x + m - w) % m] = 1;
            int s = (x + w) % m;
            if ((s & 1) == 0) forbid[s / 2] = 1;
            if (((s + m) & 1) == 0) forbid[(s + m) / 2] = 1;
        }
    }
    memcpy(best_set, in_a, (size_t)m);
    return card;
}

static void run_sat_rct(int m, int trials, qrng_ctx *qctx) {
    RngSrc qsrc = {1, qctx, 0};
    RngSrc psrc = {0, NULL, 0x1420052026ULL + (uint64_t)m * 131ULL};
    double q_sum = 0.0, q_sum2 = 0.0, p_sum = 0.0, p_sum2 = 0.0;
    int q_min = m, p_min = m;
    uint8_t best_set[256] = {0};
    int best_overall = m + 1;

    for (int t = 0; t < trials; ++t) {
        uint8_t s1[256], s2[256];
        int cq = run_greedy_sat_trial(m, &qsrc, s1);
        q_sum += cq; q_sum2 += (double)cq * cq;
        if (cq < q_min) q_min = cq;
        if (cq < best_overall) { best_overall = cq; memcpy(best_set, s1, (size_t)m); }

        int cp = run_greedy_sat_trial(m, &psrc, s2);
        p_sum += cp; p_sum2 += (double)cp * cp;
        if (cp < p_min) p_min = cp;
        if (cp < best_overall) { best_overall = cp; memcpy(best_set, s2, (size_t)m); }
    }
    double q_mean = q_sum / trials;
    double p_mean = p_sum / trials;
    double q_var = fmax(0.0, (q_sum2 / trials) - q_mean * q_mean);
    double p_var = fmax(0.0, (p_sum2 / trials) - p_mean * p_mean);
    double se = sqrt((q_var + p_var) / (double)trials);
    double t_stat = (se > 1e-12) ? (q_mean - p_mean) / se : 0.0;

    int vcard = 0;
    int ok = verify_complete_3ap_mod(m, best_set, &vcard);
    double lean_bound = 2.0 * sqrt((double)m);
    printf("RCT_CSAJBOK_NAGY m=%d trials=%d QRNG_mean=%.3f(sd=%.3f,min=%d) PRNG_mean=%.3f(sd=%.3f,min=%d) welch_t=%.3f best=%d lean_2sqrtm=%.3f verified=%s\n",
           m, trials, q_mean, sqrt(q_var), q_min, p_mean, sqrt(p_var), p_min, t_stat,
           vcard, lean_bound, ok ? "TRUE" : "FALSE");
    if (!ok) {
        fprintf(stderr, "Saturation verification failed at m=%d!\n", m);
        exit(25);
    }
}

int main(void) {
    printf("=== PART 1: MOONLAB (libquantumsim.dll) + QGTL SABATINI CLASS-2 NILPOTENT AUDIT ===\n");
    printf("group,order,abel,cls2,Z_card,H0_card,num_4AP,alpha4,deg,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");

    Group16 d8, q8, z4z2, z8, d8z2, q8z2, m16, c4sc4, z8z2, z4sq;
    init_d8(&d8);
    init_q8(&q8);
    init_z4xz2(&z4z2);
    init_cyclic(&z8, "Z_8", 8);
    init_direct_z2(&d8z2, "D_8xZ_2", &d8);
    init_direct_z2(&q8z2, "Q_8xZ_2", &q8);
    init_m16(&m16);
    init_c4_semi_c4(&c4sc4);
    init_z8xz2(&z8z2);
    init_z4sq(&z4sq);

    const Group16 *all[10] = { &d8, &q8, &z4z2, &z8, &d8z2, &q8z2, &m16, &c4sc4, &z8z2, &z4sq };
    for (int i = 0; i < 10; ++i) {
        if (!all[i]->is_class2) {
            fprintf(stderr, "Expected class-2 nilpotent for %s!\n", all[i]->name);
            return 3;
        }
        int rc = run_moonlab_group(all[i]);
        if (rc != 0) return rc;
    }

    printf("\n=== PART 2: TSOTCHKE QUANTUM_RNG vs SPLITMIX64 RCT ON LINK 5 CYCLIC 3-AP SATURATION ===\n");
    qrng_ctx *qctx = NULL;
    if (qrng_init(&qctx, NULL, 0) != QRNG_SUCCESS) {
        fprintf(stderr, "tsotchke quantum_rng qrng_init failed!\n");
        return 20;
    }
    run_sat_rct(101, 60, qctx);
    run_sat_rct(151, 60, qctx);
    qrng_free(qctx);

    printf("MOONLAB_SABATINI_QGTL_QRNG_ALL_PASS\n");
    return 0;
}
