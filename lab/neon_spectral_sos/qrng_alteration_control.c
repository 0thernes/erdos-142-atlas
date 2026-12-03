/*
 * qrng_alteration_control.c
 *
 * Deterministic Seeded QRNG Monte Carlo Control Benchmark comparing:
 *   1. Classical random alteration (sample x in [N] with prob p = (2N)^{-1/2} via
 *      quantum_rng.o, delete one element from every realized 3-AP) -> Theta(N^{1/2}),
 *   2. Exact r_3(N) (from lab/out/results.json),
 *   3. Our Lean-proved Biased-Fourier Order-2 Lasserre barrier L_2^{bern}(N) = Omega(N^{2/3}).
 *
 * Links directly against Tsotchke quantum_rng (quantum_rng.o) with deterministic seed
 * "ERDOS142-NEON-SOS-2026" (honoring quantum_rng.h's exact determinism contract).
 * Epistemic label: computer-assisted empirical control.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "quantum_rng.h"

static double qrng_uniform01(qrng_ctx *ctx) {
    uint64_t r = qrng_uint64(ctx);
    return (double)(r >> 11) * (1.0 / 9007199254740992.0);
}

static int run_one_alteration(qrng_ctx *ctx, int N, double p, uint8_t *in_set) {
    for (int i = 0; i < N; ++i) {
        in_set[i] = (qrng_uniform01(ctx) < p) ? 1 : 0;
    }
    /* Greedy alteration: remove middle element b of every realized 3-AP (a, b, 2b - a) */
    for (int a = 0; a < N; ++a) {
        if (!in_set[a]) continue;
        for (int b = a + 1; b < N; ++b) {
            if (!in_set[b]) continue;
            int c = 2 * b - a;
            if (c < N && in_set[c]) {
                in_set[b] = 0;
            }
        }
    }
    int cnt = 0;
    for (int i = 0; i < N; ++i) cnt += in_set[i];
    /* Verify 3-AP-free after alteration */
    for (int a = 0; a < N; ++a) {
        if (!in_set[a]) continue;
        for (int b = a + 1; b < N; ++b) {
            if (!in_set[b]) continue;
            int c = 2 * b - a;
            if (c < N && in_set[c]) {
                fprintf(stderr, "FATAL: 3-AP survived alteration!\n");
                exit(1);
            }
        }
    }
    return cnt;
}

static double solve_bern_margin(int N) {
    /* Exact root of F_N(p) = (1-p)^3 - 3*N*p^3 - 6*p*(1-p)*(1+p) = 0 */
    double lo = 0.0, hi = 0.5;
    for (int it = 0; it < 100; ++it) {
        double mid = 0.5 * (lo + hi);
        double q = 1.0 - mid;
        double f = q * q * q - 3.0 * (double)N * mid * mid * mid - 6.0 * mid * q * (1.0 + mid);
        if (f >= 0.0) lo = mid; else hi = mid;
    }
    return (double)N * lo;
}

int main(void) {
    const char *seed_str = "ERDOS142-NEON-SOS-2026";
    qrng_ctx *ctx = NULL;
    if (qrng_init(&ctx, (const uint8_t *)seed_str, strlen(seed_str)) != QRNG_SUCCESS) {
        fprintf(stderr, "qrng_init failed\n");
        return 1;
    }

    int Ns[] = {20, 40, 60, 100, 150, 200};
    int r3s[] = {9, 15, 19, 27, 35, 41}; /* Exact verified r_3(N) from lab/out/results.json */
    int trials = 500;
    uint8_t in_set[256];

    printf("{\n  \"seed\": \"%s\",\n  \"trials_per_N\": %d,\n  \"rows\": [\n", seed_str, trials);
    for (int idx = 0; idx < 6; ++idx) {
        int N = Ns[idx];
        double p_opt = 1.0 / sqrt(2.0 * (double)N);
        double sum = 0.0, sum2 = 0.0;
        int best = 0;
        for (int t = 0; t < trials; ++t) {
            int sz = run_one_alteration(ctx, N, p_opt, in_set);
            sum += (double)sz;
            sum2 += (double)sz * (double)sz;
            if (sz > best) best = sz;
        }
        double mean = sum / (double)trials;
        double sd = sqrt(fmax(0.0, sum2 / (double)trials - mean * mean));
        double bern_l2 = solve_bern_margin(N);
        printf(
            "    {\"N\": %d, \"r3_exact\": %d, \"p_alter\": %.6f, "
            "\"qrng_alter_mean\": %.4f, \"qrng_alter_sd\": %.4f, \"qrng_alter_max\": %d, "
            "\"bern_L2_exact\": %.4f, \"ratio_L2_over_alter\": %.4f}%s\n",
            N, r3s[idx], p_opt, mean, sd, best, bern_l2, bern_l2 / mean,
            (idx + 1 < 6) ? "," : ""
        );
    }
    printf("  ]\n}\n");
    qrng_free(ctx);
    return 0;
}
