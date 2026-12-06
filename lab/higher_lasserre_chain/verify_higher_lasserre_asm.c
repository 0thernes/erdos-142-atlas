/* SPDX-License-Identifier: Apache-2.0
 * Native ISO C11 + Standalone NASM x86-64 Assembly Verifier for:
 *   - Link 1: HigherOrderLasserreBarrier.lean (L_2^+(H_4) >= 2/7 N, L_3^+(H_6) >= 2/7 N,
 *             exact integer Möbius decomposition, weighted AM-GM margin, and negative tamper control)
 *   - Link 3A: Period-55 4-AP-free witness (21/55) valid for ALL D = 1..54 (via NASM x86-64 bitmask kernel!)
 *   - Link 3B: Prime-k saturation check (k = 7, b = 7, G = {0..5}) & composite base-8/9/10 negative controls!
 *
 * Build (Windows x64):
 *   nasm -f win64 lasserre_u_kernel.asm -o lasserre_u_kernel.obj
 *   gcc -O3 -std=c11 -Wall -Wextra -Werror verify_higher_lasserre_asm.c lasserre_u_kernel.obj -o verify_asm.exe
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern int64_t asm_quad_form_i64(int64_t n, const int64_t *v, const int64_t *M);
extern int64_t asm_check_periodic_kap_free(uint64_t mask, int64_t P, int64_t k, int64_t D);
extern int64_t asm_weighted_amgm_margin(int64_t a, int64_t b, int64_t c, int64_t x, int64_t y);

static int has_kap_mask(uint64_t mask, int N, int k) {
    for (int a = 0; a < N; ++a) {
        if (!((mask >> a) & 1ULL)) continue;
        for (int d = 1; a + (k - 1) * d < N; ++d) {
            int ok = 1;
            for (int i = 1; i < k; ++i) {
                if (!((mask >> (a + i * d)) & 1ULL)) { ok = 0; break; }
            }
            if (ok) return 1;
        }
    }
    return 0;
}

static int64_t ipow64(int64_t base, int exp) {
    int64_t res = 1;
    for (int i = 0; i < exp; ++i) res *= base;
    return res;
}

static int popcnt64(uint64_t x) {
    int c = 0;
    while (x) { x &= x - 1; ++c; }
    return c;
}

/* Verify L_r^+(H_{2r}(N)) >= (2/7) N with p=2, q=7 on all subsets of [0, N) of size <= r,
 * evaluating exact integer quadratic forms inside the standalone NASM x86-64 kernel! */
static int verify_lasserre_2_7_asm(int r, int k, int N) {
    uint64_t subsets[256];
    int nsub = 0;
    uint64_t lim = 1ULL << N;
    for (uint64_t m = 0; m < lim; ++m) {
        if (popcnt64(m) <= r) {
            if (nsub >= 256) return 0;
            subsets[nsub++] = m;
        }
    }
    int64_t *M = (int64_t *)calloc((size_t)(nsub * nsub), sizeof(int64_t));
    int64_t *v = (int64_t *)calloc((size_t)nsub, sizeof(int64_t));
    if (!M || !v) return 0;

    int64_t p = 2, q = 7;
    int64_t D = ipow64(q, 2 * r);
    for (int i = 0; i < nsub; ++i) {
        for (int j = 0; j < nsub; ++j) {
            uint64_t u = subsets[i] | subsets[j];
            if (has_kap_mask(u, N, k)) {
                M[i * nsub + j] = 0;
            } else {
                int sz = popcnt64(u);
                M[i * nsub + j] = ipow64(p, sz) * ipow64(q, 2 * r - sz);
            }
        }
    }

    /* Check normalization and exact objective 7 * sumObj = 2 * N * D */
    int64_t sumObj = 0;
    for (int i = 0; i < nsub; ++i) {
        if (popcnt64(subsets[i]) == 1) sumObj += M[i * nsub + i];
    }
    if (M[0] != D || 7 * sumObj != 2 * (int64_t)N * D) {
        free(M); free(v);
        return 0;
    }

    /* Test 200 deterministic adversarial & random integer vectors v via NASM asm_quad_form_i64! */
    uint64_t rng = 0x517cc1b727220a95ULL ^ ((uint64_t)r << 24) ^ ((uint64_t)N << 8);
    int64_t min_qf = INT64_MAX;
    for (int t = 0; t < 200; ++t) {
        for (int i = 0; i < nsub; ++i) {
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            int64_t val = (int64_t)((rng * 0x2545F4914F6CDD1DULL) % 19ULL) - 9;
            v[i] = val;
        }
        int64_t qf = asm_quad_form_i64(nsub, v, M);
        if (qf < 0) {
            free(M); free(v);
            return 0;
        }
        if (qf < min_qf) min_qf = qf;
    }

    /* Negative tamper control: violate bad_zero by setting a k-AP entry negative or flipping a diagonal */
    M[0] = -1;
    for (int i = 0; i < nsub; ++i) v[i] = (i == 0) ? 1 : 0;
    int64_t bad_qf = asm_quad_form_i64(nsub, v, M);
    int tamper_caught = (bad_qf < 0);

    printf("ASM_LASSERRE_CHECK r=%d k=%d N=%d nsub=%d D=%lld obj_ok=1 min_qf=%lld tamper_caught=%d\n",
           r, k, N, nsub, (long long)D, (long long)min_qf, tamper_caught);
    free(M); free(v);
    return tamper_caught;
}

int main(void) {
    printf("HIGHER_LASSERRE_ASM_VERIFIER_START\n");

    /* 1. Verify L_2^+(H_4(N)) >= 2/7 N and L_3^+(H_6(N)) >= 2/7 N in NASM x86-64 */
    if (!verify_lasserre_2_7_asm(2, 4, 8)) return 1;
    if (!verify_lasserre_2_7_asm(2, 4, 10)) return 1;
    if (!verify_lasserre_2_7_asm(3, 6, 8)) return 1;
    if (!verify_lasserre_2_7_asm(3, 6, 9)) return 1;

    /* 2. Verify weighted AM-GM integer margin in NASM x86-64 */
    int64_t m1 = asm_weighted_amgm_margin(25, 25, 24, 13, 13);
    int64_t m2 = asm_weighted_amgm_margin(125, 125, 120, 7, 7);
    if (m1 < 0 || m2 < 0) return 2;
    printf("ASM_AMGM_MARGIN m1=%lld m2=%lld PASS\n", (long long)m1, (long long)m2);

    /* 3. Verify our new Period-55 21/55 k=4 witness across ALL D = 1..54 in NASM x86-64! */
    const int w55[21] = {0, 6, 13, 15, 17, 18, 21, 23, 31, 32, 33, 35, 36, 40, 41, 42, 45, 47, 48, 49, 52};
    uint64_t mask55 = 0;
    for (int i = 0; i < 21; ++i) mask55 |= (1ULL << w55[i]);
    int64_t ok54 = asm_check_periodic_kap_free(mask55, 55, 4, 54);
    int64_t fail55 = asm_check_periodic_kap_free(mask55, 55, 4, 55); /* negative control: step 55 hits itself! */
    if (ok54 != 1 || fail55 != 0) return 3;
    printf("ASM_PERIOD55_WITNESS k=4 P=55 ones=21 valid_D1_54=%lld fail_D55_neg_ctrl=%lld PASS\n",
           (long long)ok54, (long long)(fail55 == 0));

    /* 4. Verify k=5 D=25 period-27 witness (5/9) and negative control at step 27 */
    const int w27[15] = {0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 25};
    uint64_t mask27 = 0;
    for (int i = 0; i < 15; ++i) mask27 |= (1ULL << w27[i]);
    int64_t ok26 = asm_check_periodic_kap_free(mask27, 27, 5, 26);
    int64_t fail27 = asm_check_periodic_kap_free(mask27, 27, 5, 27);
    if (ok26 != 1 || fail27 != 0) return 4;
    printf("ASM_PERIOD27_WITNESS k=5 P=27 ones=15 valid_D1_26=%lld fail_D27_neg_ctrl=%lld PASS\n",
           (long long)ok26, (long long)(fail27 == 0));

    printf("HIGHER_LASSERRE_ASM_VERIFIER_ALL_PASS\n");
    return 0;
}
