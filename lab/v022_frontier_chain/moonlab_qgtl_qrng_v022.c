/* SPDX-License-Identifier: Apache-2.0
 * QUARANTINED EXPLORATORY DIAGNOSTIC (strictly lab/ + Paper 6 ONLY — NEVER cited in pure-math Papers 1-5!)
 * Native ISO C11 Bridge linking BOTH Tsotchke Moonlab (`libquantumsim.dll`) AND Tsotchke Quantum RNG
 * (`quantum_rng.o`) + Exact QGTL Fubini-Study Susceptibility on Link 2's Order-64 Exponent-4 Orbits:
 *   1. 6-qubit (2^6 = 64 dim) Moonlab reduced-density-matrix entanglement entropy S_2 and exact QGTL
 *      Fubini-Study susceptibility peak comparing:
 *        - Obstructed rank-2 orbits #7 (alpha_4 = 34) and #11 ~= Twist2 (alpha_4 = 34)
 *        - Exact local-invariant twin #8 (alpha_4 = 36)
 *        - Bounced-back maximal rank-3 orbits #13 and #16 (|G'|=8, alpha_4 = 36)
 *   2. Pre-registered 40v40 QRNG vs SplitMix64 RCT on randomized greedy 4-AP-free subset search
 *      on Orbit #11 (Twist2, alpha_4 = 34) with honest two-sided Welch z-score & null reporting!
 */
#include "state.h"
#include "quantum_rng.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int id;
    const char *label;
    uint8_t a01, a02, a12, d0, d1, d2;
    int alpha4;
    uint64_t witness;
} OrbDiag;

static void compute_sq(const OrbDiag *o, uint8_t sq[8]) {
    for (uint8_t x = 0; x < 8; ++x) {
        uint8_t b0 = x & 1, b1 = (x >> 1) & 1, b2 = (x >> 2) & 1;
        sq[x] = (b0 ? o->d0 : 0) ^ (b1 ? o->d1 : 0) ^ (b2 ? o->d2 : 0)
              ^ ((b0 & b1) ? o->a01 : 0) ^ ((b0 & b2) ? o->a02 : 0) ^ ((b1 & b2) ? o->a12 : 0);
    }
}

static uint64_t make_36_mask(const uint8_t chi[8]) {
    uint64_t m = 0xFFULL;
    for (int a = 1; a < 8; ++a) {
        uint8_t sl = 0;
        for (int z = 0; z < 8; ++z)
            if (__builtin_parity(chi[a] & z) == 0) sl |= (uint8_t)(1u << z);
        m |= ((uint64_t)sl) << (8 * a);
    }
    return m;
}

static int run_moonlab_orbit(const OrbDiag *o) {
    /* 6-qubit state (dim = 64) encoding uniform superposition over the extremal 4-AP-free witness S */
    const uint32_t dim = 64;
    int deg = __builtin_popcountll(o->witness);
    if (deg != o->alpha4) return 10;

    complex_t amps[64];
    double inv_sqrt = 1.0 / sqrt((double)deg);
    for (uint32_t i = 0; i < dim; ++i) {
        amps[i] = (((o->witness >> i) & 1ULL) != 0) ? inv_sqrt : 0.0;
    }

    quantum_state_t st = {0};
    if (quantum_state_from_amplitudes(&st, amps, dim) != QS_SUCCESS) return 11;

    /* Partial trace over the central N_8 fiber (low 3 qubits: 0,1,2) leaving quotient F_2^3 (qubits 3,4,5) */
    int removed[3] = {0, 1, 2};
    complex_t rho[64];
    memset(rho, 0, sizeof(rho));
    if (quantum_state_partial_trace(&st, removed, 3, rho) != QS_SUCCESS) return 12;

    double tr = 0.0, purity = 0.0;
    for (int i = 0; i < 8; ++i) {
        tr += creal(rho[i * 8 + i]);
        for (int j = 0; j < 8; ++j) {
            complex_t v = rho[i * 8 + j];
            purity += creal(v) * creal(v) + cimag(v) * cimag(v);
        }
    }
    double s2 = (purity > 0.0) ? -log2(purity) : 0.0;
    if (fabs(s2) < 1e-14) s2 = 0.0;

    /* Exact QGTL Fubini-Study susceptibility g_{bb}(beta) = Var_beta(E)/4 over the 64 elements
     * using local 4-AP participation degree E(g) = # of 4-APs containing g in S vs complement */
    uint8_t sq[8];
    compute_sq(o, sq);
    double deg4[64];
    for (int g = 0; g < 64; ++g) {
        int x = g >> 3, z = g & 7;
        int cnt = 0;
        for (int u = 1; u < 8; ++u) {
            int d = sq[u];
            int in_x = ((o->witness >> (8 * x + (z ^ d))) & 1ULL) != 0;
            uint8_t sy = (uint8_t)((o->witness >> (8 * (x ^ u))) & 0xFF);
            int pair_y = 0;
            for (int w = 0; w < 8; ++w)
                if (((sy >> w) & 1) && ((sy >> (w ^ d)) & 1)) { pair_y = 1; break; }
            if (in_x && pair_y) cnt++;
        }
        deg4[g] = (double)cnt;
    }
    double peak_gbb = 0.0, peak_beta = 0.0;
    for (int bi = 1; bi <= 80; ++bi) {
        double beta = 0.05 * bi;
        double Z = 0.0, m1 = 0.0, m2 = 0.0;
        for (int g = 0; g < 64; ++g) {
            double w = exp(-beta * deg4[g]);
            Z += w; m1 += w * deg4[g]; m2 += w * deg4[g] * deg4[g];
        }
        double mean = m1 / Z;
        double var = (m2 / Z) - mean * mean;
        double gbb = 0.25 * var;
        if (gbb > peak_gbb) { peak_gbb = gbb; peak_beta = beta; }
    }

    quantum_state_free(&st);
    printf("MOONLAB_ORBIT id=%d label=%s alpha4=%d trace=%.6f purity=%.6f S2_fiber=%.6f QGTL_peak_gbb=%.6f peak_beta=%.2f\n",
           o->id, o->label, o->alpha4, tr, purity, s2, peak_gbb, peak_beta);
    return 0;
}

static uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int ap4_free_fast(uint64_t mask, const uint8_t sq[8]) {
    for (int u = 1; u < 8; ++u) {
        int d = sq[u];
        for (int x = 0; x < 8; ++x) {
            uint8_t sx = (uint8_t)((mask >> (8 * x)) & 0xFF);
            int h1 = 0;
            for (int z = 0; z < 8; ++z) if (((sx >> z) & 1) && ((sx >> (z ^ d)) & 1)) { h1 = 1; break; }
            if (!h1) continue;
            uint8_t sy = (uint8_t)((mask >> (8 * (x ^ u))) & 0xFF);
            for (int w = 0; w < 8; ++w) if (((sy >> w) & 1) && ((sy >> (w ^ d)) & 1)) return 0;
        }
    }
    return 1;
}

static int greedy_trial(const uint8_t sq[8], int use_qrng, qrng_ctx *qctx, uint64_t *sm_state) {
    int perm[64];
    for (int i = 0; i < 64; ++i) perm[i] = i;
    for (int i = 63; i > 0; --i) {
        uint64_t r = use_qrng ? qrng_uint64(qctx) : splitmix64_next(sm_state);
        int j = (int)(r % (uint64_t)(i + 1));
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint64_t mask = 0;
    int cnt = 0;
    for (int i = 0; i < 64; ++i) {
        uint64_t cand = mask | (1ULL << perm[i]);
        if (ap4_free_fast(cand, sq)) { mask = cand; cnt++; }
    }
    return cnt;
}

int main(void) {
    printf("MOONLAB_QGTL_QRNG_V022_START\n");
    printf("QUARANTINE_NOTE=Exploratory_diagnostic_only_never_cited_in_pure_math_Papers_1_to_5\n");

    const uint8_t chi8[8]  = {0, 1, 2, 3, 6, 7, 4, 5};
    const uint8_t chi13[8] = {0, 1, 3, 3, 7, 6, 5, 5};
    const uint8_t chi16[8] = {0, 4, 2, 6, 1, 5, 3, 7};

    OrbDiag orbs[5] = {
        { 7, "rk2_obstructed_#7",  1,2,0, 1,2,1, 34, 0x55551199993355ffULL},
        {11, "rk2_Twist2_#11",     1,2,0, 4,1,3, 34, 0x0999c3c3a5550fffULL},
        { 8, "rk2_twin_#8",        1,2,0, 1,2,4, 36, make_36_mask(chi8)},
        {13, "rk3_bounce_#13",     1,2,4, 1,1,1, 36, make_36_mask(chi13)},
        {16, "rk3_bounce_#16",     1,2,4, 4,6,7, 36, make_36_mask(chi16)},
    };
    for (int i = 0; i < 5; ++i) {
        int rc = run_moonlab_orbit(&orbs[i]);
        if (rc != 0) {
            fprintf(stderr, "Moonlab orbit %d failed rc=%d\n", orbs[i].id, rc);
            return rc;
        }
    }

    /* Pre-registered 40 vs 40 QRNG vs SplitMix64 RCT on Orbit #11 (Twist2, alpha_4 = 34) */
    uint8_t sq11[8];
    compute_sq(&orbs[1], sq11);
    qrng_ctx *qctx = NULL;
    if (qrng_init(&qctx, NULL, 0) != QRNG_SUCCESS) {
        fprintf(stderr, "qrng_init failed!\n");
        return 20;
    }
    uint64_t sm_state = 0x202612060022ULL;
    const int N_TRIALS = 40;
    double q_sum = 0.0, q_sq = 0.0, s_sum = 0.0, s_sq = 0.0;
    int q_max = 0, s_max = 0;
    for (int t = 0; t < N_TRIALS; ++t) {
        int qv = greedy_trial(sq11, 1, qctx, &sm_state);
        int sv = greedy_trial(sq11, 0, NULL, &sm_state);
        q_sum += qv; q_sq += (double)qv * qv; if (qv > q_max) q_max = qv;
        s_sum += sv; s_sq += (double)sv * sv; if (sv > s_max) s_max = sv;
    }
    qrng_free(qctx);

    double q_mean = q_sum / N_TRIALS, s_mean = s_sum / N_TRIALS;
    double q_var = (q_sq / N_TRIALS - q_mean * q_mean) * N_TRIALS / (N_TRIALS - 1);
    double s_var = (s_sq / N_TRIALS - s_mean * s_mean) * N_TRIALS / (N_TRIALS - 1);
    double se = sqrt((q_var + s_var) / N_TRIALS);
    double z = (se > 1e-12) ? (q_mean - s_mean) / se : 0.0;
    printf("QRNG_VS_SPLITMIX_RCT_TWIST2 n=%d qrng_mean=%.3f(max=%d) splitmix_mean=%.3f(max=%d) welch_z=%.3f verdict=%s\n",
           N_TRIALS, q_mean, q_max, s_mean, s_max, z,
           (fabs(z) < 1.96) ? "HONEST_NULL_NO_QUANTUM_ADVANTAGE" : "EXPLORATORY_DIFF");
    printf("MOONLAB_QGTL_QRNG_V022_PASS\n");
    return 0;
}
