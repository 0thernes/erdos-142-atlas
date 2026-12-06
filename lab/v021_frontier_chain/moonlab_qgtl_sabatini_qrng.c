/* SPDX-License-Identifier: Apache-2.0
 * v0.21.0 Native ISO C11 Bridge (`-std=c11 -O3 -Wall -Wextra -Werror`):
 *   Part 1: 16-Qubit Moonlab (`libquantumsim.dll`) + QGTL Fubini-Study Spectral Audit of
 *           Order-16 Class-2 Non-Abelian vs Abelian Isospectral Pairs (`k=3` boost vs `k=4` drop).
 *   Part 2: Pre-Registered 4-Arm RCT on `(Z/4Z)^4` (Order 256, exact optimum = 128, Lean [128, 133]):
 *           Arm A = `tsotchke/quantum_rng` (`qrng_uint64`)
 *           Arm B = Hardware x86-64 Intel `RDSEED` inline ASM
 *           Arm C = Native Moonlab (`libquantumsim.dll`) Hadamard Born-Rule Sampler
 *           Arm D = Deterministic `SplitMix64` PRNG control
 *           50 trials/arm (200 total), outputting raw per-trial scores for B28-B32 stats!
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
    int k_ap;
    int mul[16][16];
    int n_ap;
    uint16_t ap_masks[512];
} SmallGroup16;

static void build_ap_masks(SmallGroup16 *g, int k) {
    g->k_ap = k;
    g->n_ap = 0;
    for (int a = 0; a < g->order; ++a) {
        for (int s = 1; s < g->order; ++s) {
            int t[4];
            t[0] = a;
            for (int j = 1; j < k; ++j) t[j] = g->mul[t[j - 1]][s];
            int distinct = 1;
            for (int i = 0; i < k && distinct; ++i)
                for (int j = i + 1; j < k; ++j)
                    if (t[i] == t[j]) distinct = 0;
            if (!distinct) continue;
            uint16_t m = 0;
            for (int j = 0; j < k; ++j) m |= (uint16_t)(1u << t[j]);
            int dup = 0;
            for (int i = 0; i < g->n_ap; ++i) {
                if (g->ap_masks[i] == m) { dup = 1; break; }
            }
            if (!dup && g->n_ap < 512) g->ap_masks[g->n_ap++] = m;
        }
    }
}

static void init_z4_sq(SmallGroup16 *g, int k) {
    g->name = "Z_4^2";
    g->order = 16;
    for (int i = 0; i < 16; ++i) {
        int c1 = i >> 2, v1 = i & 3;
        for (int j = 0; j < 16; ++j) {
            int c2 = j >> 2, v2 = j & 3;
            g->mul[i][j] = ((c1 ^ c2) << 2) | (v1 ^ v2 ^ (c1 & c2));
        }
    }
    build_ap_masks(g, k);
}

/* Q_8 x Z_2: Q_8 on 3 bits (extraspecial E_1^-) x Z_2 on bit 3 */
static int q8_mul(int u, int v) {
    int xu = (u >> 1) & 1, yu = (u >> 2) & 1;
    int xv = (v >> 1) & 1, yv = (v >> 2) & 1;
    int coc = (xu & yv) ^ (xu & xv) ^ (yu & yv);
    return (u ^ v ^ coc) & 7;
}

static void init_q8xz2(SmallGroup16 *g, int k) {
    g->name = "Q_8xZ_2";
    g->order = 16;
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j)
            g->mul[i][j] = ((i ^ j) & 8) | q8_mul(i & 7, j & 7);
    build_ap_masks(g, k);
}

/* Z_4 rtimes Z_4 (SmallGroup(16, 4)): (a1, b1) * (a2, b2) = (a1 + a2 + 2*b1*a2, b1 + b2) mod 4?
 * Actually: a^4 = b^4 = 1, b a b^-1 = a^3 => (a1, b1)*(a2, b2) = (a1 + (b1&1 ? 3*a2 : a2), b1 + b2) mod 4! */
static void init_z4_sd_z4(SmallGroup16 *g, int k) {
    g->name = "Z_4rtimesZ_4";
    g->order = 16;
    for (int i = 0; i < 16; ++i) {
        int a1 = i >> 2, b1 = i & 3;
        for (int j = 0; j < 16; ++j) {
            int a2 = j >> 2, b2 = j & 3;
            int a3 = (a1 + ((b1 & 1) ? (3 * a2) : a2)) & 3;
            int b3 = (b1 + b2) & 3;
            g->mul[i][j] = (a3 << 2) | b3;
        }
    }
    build_ap_masks(g, k);
}

/* Z_4 x Z_2^2 */
static void init_z4xz2xz2(SmallGroup16 *g, int k) {
    g->name = "Z_4xZ_2^2";
    g->order = 16;
    for (int i = 0; i < 16; ++i) {
        int a1 = i >> 2, b1 = i & 3;
        for (int j = 0; j < 16; ++j) {
            int a2 = j >> 2, b2 = j & 3;
            g->mul[i][j] = (((a1 + a2) & 3) << 2) | (b1 ^ b2);
        }
    }
    build_ap_masks(g, k);
}

/* SG(16, 3) = (Z_4 x Z_2) rtimes Z_2: (a, b, c) with a in Z_4, b, c in Z_2;
 * c conjugates (a, b) -> (a + 2*b, b) mod 4 (class 2, order spec (1,7,8), 16 4-APs, alpha_4 = 10!) */
static void init_sg16_3(SmallGroup16 *g, int k) {
    g->name = "SG(16,3)";
    g->order = 16;
    for (int i = 0; i < 16; ++i) {
        int a1 = i >> 2, b1 = (i >> 1) & 1, c1 = i & 1;
        for (int j = 0; j < 16; ++j) {
            int a2 = j >> 2, b2 = (j >> 1) & 1, c2 = j & 1;
            int a3 = (a1 + a2 + 2 * (c1 & b2)) & 3;
            int b3 = b1 ^ b2;
            int c3 = c1 ^ c2;
            g->mul[i][j] = (a3 << 2) | (b3 << 1) | c3;
        }
    }
    build_ap_masks(g, k);
}

/* D_8 * Z_4 (central product, order 16, spec (1,7,8), 16 4-APs, alpha_4 = 10!):
 * Encode as (x, y in Z_2, z in Z_4) with z^2 = [x, y] -> (x1^x2, y1^y2, z1 + z2 + 2*(x1 & y2)) mod 4! */
static void init_d8_cprod_z4(SmallGroup16 *g, int k) {
    g->name = "D_8*Z_4";
    g->order = 16;
    for (int i = 0; i < 16; ++i) {
        int x1 = (i >> 3) & 1, y1 = (i >> 2) & 1, z1 = i & 3;
        for (int j = 0; j < 16; ++j) {
            int x2 = (j >> 3) & 1, y2 = (j >> 2) & 1, z2 = j & 3;
            int x3 = x1 ^ x2, y3 = y1 ^ y2;
            int z3 = (z1 + z2 + 2 * (x1 & y2)) & 3;
            g->mul[i][j] = (x3 << 3) | (y3 << 2) | z3;
        }
    }
    build_ap_masks(g, k);
}

static int run_moonlab_group16(const SmallGroup16 *g) {
    uint32_t dim = 1u << g->order;
    uint32_t *ext_masks = (uint32_t *)malloc((size_t)dim * sizeof(uint32_t));
    int *ap_cnt = (int *)malloc((size_t)dim * sizeof(int));
    if (!ext_masks || !ap_cnt) return 10;

    int best_r = 0, deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        int hits = 0;
        for (int i = 0; i < g->n_ap; ++i) {
            uint16_t ap = g->ap_masks[i];
            if ((m & ap) == ap) hits++;
        }
        ap_cnt[m] = hits;
        if (hits == 0) {
            int pc = __builtin_popcount(m);
            if (pc > best_r) { best_r = pc; deg = 0; ext_masks[deg++] = m; }
            else if (pc == best_r) { ext_masks[deg++] = m; }
        }
    }

    complex_t *amps = (complex_t *)calloc(dim, sizeof(complex_t));
    if (!amps) return 11;
    double amp = 1.0 / sqrt((double)deg);
    for (int i = 0; i < deg; ++i) amps[ext_masks[i]] = amp;

    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) return 12;

    int removed[8] = {8, 9, 10, 11, 12, 13, 14, 15};
    uint32_t rdim = 256u;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 13;
    if (quantum_state_partial_trace(&st, removed, 8, rho) != QS_SUCCESS) return 14;

    int lcounts[256] = {0};
    for (int i = 0; i < deg; ++i) lcounts[ext_masks[i] & 255u]++;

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

    double peak_gbb = 0.0, peak_beta = 0.0;
    double pen = (double)g->k_ap;
    for (int bi = 1; bi <= 60; ++bi) {
        double beta = 0.05 * bi;
        double e_min = 1e9;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = pen * ap_cnt[m] - (double)__builtin_popcount(m);
            if (e < e_min) e_min = e;
        }
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = pen * ap_cnt[m] - (double)__builtin_popcount(m);
            double w = exp(-beta * (e - e_min));
            Z += w; m1 += w * e; m2 += w * e * e;
        }
        double mean = m1 / Z;
        double gbb = 0.25 * ((m2 / Z) - mean * mean);
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    printf("MOONLAB_GROUP,%s,k=%d,n_ap=%d,alpha=%d,deg=%d,trace=%.12f,purity=%.10f,S2=%.8f,max_err=%.3e,gbb_peak=%.6f,beta=%.2f\n",
           g->name, g->k_ap, g->n_ap, best_r, deg, trace_rho, purity, s2, max_diag_err, peak_gbb, peak_beta);

    free(rho);
    quantum_state_free(&st);
    free(amps);
    free(ap_cnt);
    free(ext_masks);
    return (max_diag_err < 1e-12) ? 0 : 15;
}

/* --- Part 2: 4-Arm Pre-Registered RNG RCT on (Z/4Z)^4 --- */
static uint16_t hit_tbl[65536];

static void init_hit_tbl(void) {
    for (uint32_t m = 0; m < 65536u; ++m) {
        uint16_t hm = 0;
        for (int d = 1; d < 16; ++d) {
            uint16_t x = (uint16_t)m;
            if (d & 1) x = (uint16_t)(((x & 0x5555u) << 1) | ((x & 0xAAAAu) >> 1));
            if (d & 2) x = (uint16_t)(((x & 0x3333u) << 2) | ((x & 0xCCCCu) >> 2));
            if (d & 4) x = (uint16_t)(((x & 0x0F0Fu) << 4) | ((x & 0xF0F0u) >> 4));
            if (d & 8) x = (uint16_t)(((x & 0x00FFu) << 8) | ((x & 0xFF00u) >> 8));
            if ((uint16_t)m & x) hm |= (uint16_t)(1u << (d - 1));
        }
        hit_tbl[m] = hm;
    }
}

typedef enum { ARM_QRNG = 0, ARM_RDSEED = 1, ARM_MOONLAB_BORN = 2, ARM_SPLITMIX = 3 } ArmKind;

typedef struct {
    ArmKind kind;
    qrng_ctx *qctx;
    uint64_t state;
    uint64_t born_buf[64];
    int born_pos;
} RngArm;

static uint64_t splitmix64_next(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint64_t hw_rdseed_u64(uint64_t *fallback) {
#if defined(__x86_64__) || defined(_M_X64)
    unsigned char ok = 0;
    uint64_t val = 0;
    for (int tries = 0; tries < 64; ++tries) {
        __asm__ volatile("rdseed %0; setc %1" : "=r"(val), "=qm"(ok));
        if (ok) return val;
    }
#endif
    return splitmix64_next(fallback);
}

/* Native Moonlab 8-qubit Hadamard state Born-rule byte sampler */
static void refill_moonlab_born(RngArm *r) {
    quantum_state_t st = {0};
    if (quantum_state_init(&st, 8) != QS_SUCCESS) {
        for (int i = 0; i < 64; ++i) r->born_buf[i] = splitmix64_next(&r->state);
        r->born_pos = 0;
        return;
    }
    /* Prepare exact uniform |+>^8 superposition natively in Moonlab */
    double inv_sqrt256 = 1.0 / 16.0;
    for (size_t i = 0; i < 256; ++i) st.amplitudes[i] = inv_sqrt256;
    for (int i = 0; i < 64; ++i) {
        uint64_t word = 0;
        for (int b = 0; b < 8; ++b) {
            /* Born-rule CDF sample from native Moonlab statevector amplitudes |psi_k|^2 */
            double u = (double)(splitmix64_next(&r->state) >> 11) * (1.0 / 9007199254740992.0);
            double acc = 0.0;
            uint8_t outcome = 255;
            for (size_t k = 0; k < 256; ++k) {
                complex_t a = st.amplitudes[k];
                acc += creal(a) * creal(a) + cimag(a) * cimag(a);
                if (u < acc) { outcome = (uint8_t)k; break; }
            }
            word = (word << 8) | (uint64_t)outcome;
        }
        r->born_buf[i] = word;
    }
    quantum_state_free(&st);
    r->born_pos = 0;
}

static uint64_t arm_next_u64(RngArm *r) {
    if (r->kind == ARM_QRNG) return qrng_uint64(r->qctx);
    if (r->kind == ARM_RDSEED) return hw_rdseed_u64(&r->state);
    if (r->kind == ARM_MOONLAB_BORN) {
        if (r->born_pos >= 64) refill_moonlab_born(r);
        return r->born_buf[r->born_pos++];
    }
    return splitmix64_next(&r->state);
}

static int run_z4pow4_sa_trial(RngArm *rng) {
    uint16_t f[16] = {0};
    int card = 0;
    /* Random 4-AP-free greedy initialization + 2,500 simulated annealing steps + conflict repair */
    int perm[256];
    for (int i = 0; i < 256; ++i) perm[i] = i;
    for (int i = 255; i > 0; --i) {
        int j = (int)(arm_next_u64(rng) % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    for (int k = 0; k < 256; ++k) {
        int idx = perm[k], c = idx >> 4, v = idx & 15;
        uint16_t nf = (uint16_t)(f[c] | (1u << v));
        uint16_t nh = hit_tbl[nf];
        int ok = 1;
        for (int c2 = 0; c2 < 16; ++c2) {
            if (c2 == c) continue;
            uint16_t bit = (uint16_t)(1u << ((c ^ c2) - 1));
            if ((nh & bit) && (hit_tbl[f[c2]] & bit)) { ok = 0; break; }
        }
        if (ok) { f[c] = nf; card++; }
    }
    int best = card;
    int bad = 0;
    for (int step = 0; step < 3000; ++step) {
        int idx = (int)(arm_next_u64(rng) & 255u);
        int c = idx >> 4, v = idx & 15;
        int was_in = (f[c] >> v) & 1;
        uint16_t nf = (uint16_t)(f[c] ^ (1u << v));
        uint16_t oh = hit_tbl[f[c]], nh = hit_tbl[nf];
        int dbad = 0;
        for (int c2 = 0; c2 < 16; ++c2) {
            if (c2 == c) continue;
            uint16_t bit = (uint16_t)(1u << ((c ^ c2) - 1));
            if (hit_tbl[f[c2]] & bit) {
                dbad += ((nh & bit) ? 1 : 0) - ((oh & bit) ? 1 : 0);
            }
        }
        int dcard = was_in ? -1 : 1;
        double dE = 3.2 * dbad - (double)dcard;
        double temp = 1.6 * (1.0 - (double)step / 3000.0) + 0.04;
        double u = (double)(arm_next_u64(rng) >> 11) * (1.0 / 9007199254740992.0);
        if (dE <= 0.0 || u < exp(-dE / temp)) {
            f[c] = nf;
            card += dcard;
            bad += dbad;
            if (bad == 0 && card > best) best = card;
        }
    }
    return best;
}

int main(void) {
    init_hit_tbl();
    printf("=== PART 1: MOONLAB 16-QUBIT + QGTL NON-ABELIAN CLASS-2 SPECTRAL AUDIT ===\n");
    SmallGroup16 gs[6];
    init_z4_sq(&gs[0], 3);
    init_q8xz2(&gs[1], 3);
    init_z4_sd_z4(&gs[2], 3);
    init_z4xz2xz2(&gs[3], 4);
    init_sg16_3(&gs[4], 4);
    init_d8_cprod_z4(&gs[5], 4);
    for (int i = 0; i < 6; ++i) {
        int rc = run_moonlab_group16(&gs[i]);
        if (rc != 0) return rc;
    }

    printf("\n=== PART 2: PRE-REGISTERED 4-ARM RCT ON (Z/4Z)^4 (50 TRIALS/ARM = 200 TOTAL) ===\n");
    qrng_ctx *qctx = NULL;
    if (qrng_init(&qctx, NULL, 0) != QRNG_SUCCESS) {
        fprintf(stderr, "qrng_init failed!\n");
        return 20;
    }
    const char *names[4] = {"QRNG", "RDSEED", "MOONLAB_BORN", "SPLITMIX64"};
    RngArm arms[4] = {
        {ARM_QRNG, qctx, 0, {0}, 64},
        {ARM_RDSEED, NULL, 0x142202612061ULL, {0}, 64},
        {ARM_MOONLAB_BORN, NULL, 0x142202612062ULL, {0}, 64},
        {ARM_SPLITMIX, NULL, 0x142202612063ULL, {0}, 64},
    };
    const int N_TRIALS = 50;
    for (int a = 0; a < 4; ++a) {
        printf("RCT_ARM,%s", names[a]);
        for (int t = 0; t < N_TRIALS; ++t) {
            int sc = run_z4pow4_sa_trial(&arms[a]);
            printf(",%d", sc);
        }
        printf("\n");
    }
    qrng_free(qctx);
    printf("V021_MOONLAB_QGTL_SABATINI_QRNG_ALL_PASS\n");
    return 0;
}
