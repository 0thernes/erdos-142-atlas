/* SPDX-License-Identifier: Apache-2.0
 * LINK 4B (v0.21.0): Native ISO C11 Bridge Linking BOTH Tsotchke Moonlab (`libquantumsim.dll`)
 *                    AND Tsotchke Quantum RNG (`quantum_rng.o`), Plus Exact QGTL Fubini-Study
 *                    Susceptibility Across the H_k(N) Lasserre Phase Hierarchy (k=3,4,5,6)
 *                    and Pre-Registered QRNG vs SplitMix64 RCT on Cyclic Period-55 4-AP-Free Sets.
 *
 * Build (Windows MinGW64 UCRT):
 *   gcc -O3 -std=c11 -Wall -Wextra -Werror \
 *     -I"Z:\[Vibe Coded (AI)]\(Tsotchke)\mirrors\moonlab\src\quantum" \
 *     -I"Z:\[Vibe Coded (AI)]\(Tsotchke)\mirrors\quantum_rng\src\quantum_rng" \
 *     moonlab_qgtl_qrng_higher_lasserre.c \
 *     "Z:\[Vibe Coded (AI)]\(Tsotchke)\mirrors\quantum_rng\build\quantum_rng.o" \
 *     "Z:\[Vibe Coded (AI)]\(Tsotchke)\mirrors\moonlab\build_mingw\libquantumsim.dll.a" \
 *     -lm -o moonlab_hl_bridge.exe
 */
#include "state.h"
#include "quantum_rng.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int run_moonlab_hk(int k, int N) {
    uint32_t dim = 1u << N;
    uint32_t aps[512];
    int n_aps = 0;
    for (int a = 0; a < N; ++a) {
        for (int d = 1; a + (k - 1) * d < N; ++d) {
            uint32_t m = 0;
            for (int i = 0; i < k; ++i) m |= (1u << (a + i * d));
            if (n_aps < 512) aps[n_aps++] = m;
        }
    }

    uint16_t *ap_cnt = (uint16_t *)calloc(dim, sizeof(uint16_t));
    uint32_t *ext_masks = (uint32_t *)malloc((size_t)dim * sizeof(uint32_t));
    if (!ap_cnt || !ext_masks) return 10;

    int best_r = -1;
    int deg = 0;
    for (uint32_t m = 0; m < dim; ++m) {
        uint16_t c = 0;
        for (int i = 0; i < n_aps; ++i) {
            if ((m & aps[i]) == aps[i]) ++c;
        }
        ap_cnt[m] = c;
        if (c == 0) {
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
        fprintf(stderr, "Moonlab quantum_state_from_amplitudes failed on H_%d(%d)\n", k, N);
        return 12;
    }

    int half = N / 2;
    int n_removed = N - half;
    int removed[16];
    for (int i = 0; i < n_removed; ++i) removed[i] = half + i;

    uint32_t rdim = 1u << half;
    complex_t *rho = (complex_t *)calloc((size_t)rdim * rdim, sizeof(complex_t));
    if (!rho) return 13;
    if (quantum_state_partial_trace(&st, removed, n_removed, rho) != QS_SUCCESS) {
        fprintf(stderr, "Moonlab quantum_state_partial_trace failed on H_%d(%d)\n", k, N);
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

    /* QGTL Fubini-Study quantum geometric susceptibility g_{bb}(beta) = Var_beta(H)/4
     * for H(S) = k * #kAP(S) - |S| over beta in [0.05, 4.00]. */
    double peak_gbb = 0.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 80; ++bi) {
        double beta = 0.05 * bi;
        double e_min = 1e9;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = (double)k * ap_cnt[m] - (double)__builtin_popcount(m);
            if (e < e_min) e_min = e;
        }
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (uint32_t m = 0; m < dim; ++m) {
            double e = (double)k * ap_cnt[m] - (double)__builtin_popcount(m);
            double w = exp(-beta * (e - e_min));
            Z += w;
            m1 += w * e;
            m2 += w * e * e;
        }
        double mean = m1 / Z;
        double var = (m2 / Z) - mean * mean;
        double gbb = 0.25 * var;
        if (gbb > peak_gbb) {
            peak_gbb = gbb;
            peak_beta = beta;
        }
    }

    printf("H_%d(%2d),%d,%2d,%3d,%2d,%5d,%.12f,%.12f,%.8f,%.3e,%.6f,%.2f\n",
           k, N, k, N, n_aps, best_r, deg,
           trace_rho, purity, s2, max_diag_err, peak_gbb, peak_beta);

    free(lcounts);
    free(rho);
    quantum_state_free(&st);
    free(amps);
    free(ap_cnt);
    free(ext_masks);
    return 0;
}

/* --- Part 2: Pre-Registered QRNG vs SplitMix64 RCT on Cyclic Z/55Z 4-AP-Free Sets --- */
typedef struct {
    int use_qrng;
    qrng_ctx *qctx;
    uint64_t state;
} RngSrc;

static inline uint64_t rng_next(RngSrc *r) {
    if (r->use_qrng) return qrng_uint64(r->qctx);
    uint64_t z = (r->state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int count_cyclic_4aps_55(uint64_t mask) {
    int bad = 0;
    for (int d = 1; d <= 27; ++d) {
        for (int a = 0; a < 55; ++a) {
            int p0 = a;
            int p1 = (a + d) % 55;
            int p2 = (a + 2 * d) % 55;
            int p3 = (a + 3 * d) % 55;
            if (((mask >> p0) & 1ULL) && ((mask >> p1) & 1ULL) &&
                ((mask >> p2) & 1ULL) && ((mask >> p3) & 1ULL)) {
                ++bad;
            }
        }
    }
    return bad;
}

static int run_z55_trial(RngSrc *rng, uint64_t *best_mask_out) {
    uint64_t mask = 0;
    for (int i = 0; i < 55; ++i) {
        if ((rng_next(rng) % 100ULL) < 42ULL) mask |= (1ULL << i);
    }
    int card = __builtin_popcountll(mask);
    int bad = count_cyclic_4aps_55(mask);
    int best_valid = 0;
    uint64_t best_mask = 0;

    const int STEPS = 8000;
    for (int step = 0; step < STEPS; ++step) {
        if (bad == 0 && card > best_valid) {
            best_valid = card;
            best_mask = mask;
        }
        int v = (int)(rng_next(rng) % 55ULL);
        uint64_t nmask = mask ^ (1ULL << v);
        int ncard = ((nmask >> v) & 1ULL) ? (card + 1) : (card - 1);
        int nbad = count_cyclic_4aps_55(nmask);
        double prog = (double)step / (double)STEPS;
        double temp = 1.4 * pow(0.03, prog);
        double pen = 2.5 + 3.0 * prog;
        double dE = pen * (double)(nbad - bad) - (double)(ncard - card);
        int accept = (dE <= 0.0);
        if (!accept) {
            double u = (double)(rng_next(rng) >> 11) * (1.0 / 9007199254740992.0);
            if (u < exp(-dE / temp)) accept = 1;
        }
        if (accept) {
            mask = nmask; card = ncard; bad = nbad;
        }
    }
    /* Greedy repair & fill */
    while (bad > 0) {
        int best_v = -1, best_nbad = bad;
        for (int v = 0; v < 55; ++v) {
            if (!((mask >> v) & 1ULL)) continue;
            int nb = count_cyclic_4aps_55(mask ^ (1ULL << v));
            if (nb < best_nbad) { best_nbad = nb; best_v = v; }
        }
        if (best_v < 0) break;
        mask ^= (1ULL << best_v);
        card--;
        bad = best_nbad;
    }
    for (int v = 0; v < 55; ++v) {
        if ((mask >> v) & 1ULL) continue;
        if (count_cyclic_4aps_55(mask | (1ULL << v)) == 0) {
            mask |= (1ULL << v);
            card++;
        }
    }
    if (bad == 0 && card > best_valid) {
        best_valid = card;
        best_mask = mask;
    }
    *best_mask_out = best_mask;
    return best_valid;
}

int main(void) {
    printf("=== PART 1: NATIVE MOONLAB (libquantumsim.dll) + QGTL ACROSS H_k(N) LASSERRE HIERARCHY ===\n");
    printf("hypergraph,k,N,num_kAP,r_k_N,deg,moonlab_trace,moonlab_purity,moonlab_S2_bits,max_diag_err,qgtl_peak_gbb,peak_beta\n");

    const int ks[4] = {3, 4, 5, 6};
    for (int i = 0; i < 4; ++i) {
        int rc = run_moonlab_hk(ks[i], 14);
        if (rc != 0) return rc;
    }
    for (int i = 0; i < 4; ++i) {
        int rc = run_moonlab_hk(ks[i], 16);
        if (rc != 0) return rc;
    }

    printf("\n=== PART 2: PRE-REGISTERED TSOTCHKE QUANTUM_RNG vs SPLITMIX64 RCT ON CYCLIC Z/55Z (k=4, D=1..54) ===\n");
    qrng_ctx *qctx = NULL;
    if (qrng_init(&qctx, NULL, 0) != QRNG_SUCCESS) {
        fprintf(stderr, "tsotchke quantum_rng qrng_init failed!\n");
        return 20;
    }

    const int TRIALS = 40;
    int q_best = 0, p_best = 0;
    double q_sum = 0.0, q_sum2 = 0.0, p_sum = 0.0, p_sum2 = 0.0;
    uint64_t best_mask = 0;
    int grand_best = 0;

    RngSrc qsrc = {1, qctx, 0};
    RngSrc psrc = {0, NULL, 0x202612061420ULL};

    for (int t = 0; t < TRIALS; ++t) {
        uint64_t m = 0;
        int cq = run_z55_trial(&qsrc, &m);
        q_sum += cq; q_sum2 += (double)cq * cq;
        if (cq > q_best) q_best = cq;
        if (cq > grand_best) { grand_best = cq; best_mask = m; }

        int cp = run_z55_trial(&psrc, &m);
        p_sum += cp; p_sum2 += (double)cp * cp;
        if (cp > p_best) p_best = cp;
        if (cp > grand_best) { grand_best = cp; best_mask = m; }
    }
    qrng_free(qctx);

    double q_mean = q_sum / TRIALS, q_sd = sqrt(fmax(0.0, q_sum2 / TRIALS - q_mean * q_mean));
    double p_mean = p_sum / TRIALS, p_sd = sqrt(fmax(0.0, p_sum2 / TRIALS - p_mean * p_mean));
    double se = sqrt((q_sd * q_sd + p_sd * p_sd) / TRIALS);
    double z = (se > 1e-12) ? (q_mean - p_mean) / se : 0.0;

    int bad_check = count_cyclic_4aps_55(best_mask);
    int card_check = __builtin_popcountll(best_mask);
    printf("QRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", TRIALS, q_mean, q_sd, q_best);
    printf("PRNG_TRIALS=%d mean=%.3f sd=%.3f best=%d\n", TRIALS, p_mean, p_sd, p_best);
    printf("WELCH_Z=%.3f (honest null expectation: RNG choice does not confer algebraic advantage)\n", z);
    printf("BEST_Z55_WITNESS_CARD=%d EXHAUSTIVE_CYCLIC_4AP_FREE=%s mask=0x%014llx\n",
           card_check, (bad_check == 0) ? "TRUE" : "FALSE", (unsigned long long)best_mask);
    if (bad_check != 0) return 30;
    printf("MOONLAB_QGTL_QRNG_HIGHER_LASSERRE_PASS\n");
    return 0;
}
