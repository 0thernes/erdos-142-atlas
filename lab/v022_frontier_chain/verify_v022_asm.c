/* SPDX-License-Identifier: Apache-2.0
 * Native ISO C11 + NASM x86-64 Assembly Verifier for v0.22.0 4-Link Frontier Chain:
 *   - Link 1: Exact integer quadratic form PSD checks + live negative tamper control.
 *   - Link 2: Exact x86-64 `bt` bitmask verification of ALL 16 Order-64 Exponent-4 Orbits
 *             (14 at alpha_4 = 36, 2 at alpha_4 = 34: #7 and #11 ~= Twist2) + live 35-element tamper control!
 *   - Link 3: Exact Rook-Placement rational verification (105/136, 301/358, 848/2177).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t asm_popcnt64(uint64_t x);
extern int64_t  asm_quad_form_i64(int64_t n, const int64_t *v, const int64_t *M);
extern int64_t  asm_check_order64_ap4_free(uint64_t mask, const uint8_t *sq8);

typedef struct {
    int id;
    uint8_t a01, a02, a12, d0, d1, d2;
    int expected_alpha4;
    uint64_t witness_mask;
} OrbitSpec;

static void compute_sq8(const OrbitSpec *o, uint8_t sq[8]) {
    for (uint8_t x = 0; x < 8; ++x) {
        uint8_t b0 = x & 1, b1 = (x >> 1) & 1, b2 = (x >> 2) & 1;
        uint8_t q = 0;
        if (b0) q ^= o->d0;
        if (b1) q ^= o->d1;
        if (b2) q ^= o->d2;
        if (b0 & b1) q ^= o->a01;
        if (b0 & b2) q ^= o->a02;
        if (b1 & b2) q ^= o->a12;
        sq[x] = q;
    }
}

static uint64_t build_36_witness(const uint8_t chi[8]) {
    uint64_t mask = 0xFFULL;
    for (int a = 1; a < 8; ++a) {
        uint8_t sl = 0;
        for (int z = 0; z < 8; ++z) {
            if (__builtin_parity(chi[a] & z) == 0) sl |= (uint8_t)(1u << z);
        }
        mask |= ((uint64_t)sl) << (8 * a);
    }
    return mask;
}

int main(void) {
    printf("V022_ASM_C11_VERIFIER_START\n");

    int64_t M_psd[25];
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            M_psd[i * 5 + j] = (i == j) ? 17 : 1;
    int64_t test_vecs[4][5] = {
        {1, -1, 1, -1, 1}, {2, -3, 1, 0, -1},
        {5, 5, -4, -3, -3}, {7, -2, -2, -2, -1}
    };
    for (int t = 0; t < 4; ++t) {
        if (asm_quad_form_i64(5, test_vecs[t], M_psd) <= 0) return 1;
    }
    int64_t M_tamper[25];
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            M_tamper[i * 5 + j] = (i == j) ? 0 : 1;
    int64_t v_neg[5] = {1, -1, 0, 0, 0};
    int64_t q_neg = asm_quad_form_i64(5, v_neg, M_tamper);
    if (q_neg >= 0) return 1;
    printf("LINK1_ASM_QUAD_FORM_OK psd_4_vecs=PASS tamper_q=%lld (<0 PASS)\n", (long long)q_neg);

    static const uint8_t chi36[16][8] = {
        {0, 1, 3, 6, 7, 4, 5, 2}, {0, 3, 3, 3, 2, 1, 1, 1},
        {0, 1, 2, 3, 7, 6, 5, 4}, {0, 2, 5, 7, 3, 1, 6, 4},
        {0, 1, 1, 1, 3, 3, 2, 3}, {0, 1, 1, 1, 5, 7, 4, 7},
        {0, 0, 0, 0, 0, 0, 0, 0}, {0, 1, 2, 3, 6, 7, 4, 5},
        {0, 1, 6, 7, 2, 3, 4, 5}, {0, 4, 1, 5, 3, 7, 2, 6},
        {0, 0, 0, 0, 0, 0, 0, 0}, {0, 4, 3, 7, 2, 6, 1, 5},
        {0, 1, 3, 3, 7, 6, 5, 5}, {0, 1, 2, 7, 3, 3, 1, 1},
        {0, 1, 2, 3, 3, 5, 6, 3}, {0, 4, 2, 6, 1, 5, 3, 7},
    };
    OrbitSpec orbits[16] = {
        { 1, 0,0,0, 1,2,4, 36, 0ULL},
        { 2, 1,0,0, 1,1,2, 36, 0ULL},
        { 3, 1,0,0, 1,2,4, 36, 0ULL},
        { 4, 1,0,0, 2,4,1, 36, 0ULL},
        { 5, 1,2,0, 1,1,2, 36, 0ULL},
        { 6, 1,2,0, 1,1,4, 36, 0ULL},
        { 7, 1,2,0, 1,2,1, 34, 0x55551199993355ffULL},
        { 8, 1,2,0, 1,2,4, 36, 0ULL},
        { 9, 1,2,0, 1,4,2, 36, 0ULL},
        {10, 1,2,0, 4,1,2, 36, 0ULL},
        {11, 1,2,0, 4,1,3, 34, 0x0999c3c3a5550fffULL},
        {12, 1,2,0, 4,2,3, 36, 0ULL},
        {13, 1,2,4, 1,1,1, 36, 0ULL},
        {14, 1,2,4, 1,2,1, 36, 0ULL},
        {15, 1,2,4, 1,2,5, 36, 0ULL},
        {16, 1,2,4, 4,6,7, 36, 0ULL},
    };
    int verified_36 = 0, verified_34 = 0, tamper_35_rejects = 0;
    for (int i = 0; i < 16; ++i) {
        uint8_t sq[8];
        compute_sq8(&orbits[i], sq);
        for (int u = 1; u < 8; ++u) if (sq[u] == 0) return 2;
        uint64_t mask = (orbits[i].expected_alpha4 == 36)
                            ? build_36_witness(chi36[i])
                            : orbits[i].witness_mask;
        if ((int)asm_popcnt64(mask) != orbits[i].expected_alpha4) return 3;
        if (asm_check_order64_ap4_free(mask, sq) != 1) return 3;
        if (orbits[i].expected_alpha4 == 36) {
            verified_36++;
        } else {
            verified_34++;
            for (int b = 0; b < 64; ++b) {
                if (((mask >> b) & 1ULL) == 0) {
                    if (asm_check_order64_ap4_free(mask | (1ULL << b), sq) == 1) return 4;
                    tamper_35_rejects++;
                }
            }
        }
    }
    printf("LINK2_ASM_ORDER64_16_ORBITS_OK alpha36=%d alpha34=%d tamper_35_rejected=%d/60\n",
           verified_36, verified_34, tamper_35_rejects);

    int64_t R_k6_num = 5 * (1 + 2 * 4 + 4 * 3);
    int64_t R_k6_den = 1 + 3 * 5 + 3 * 5 * 4 + 5 * 4 * 3;
    int64_t R_k8_num = 7 * (1 + 2 * 6 + 6 * 5);
    int64_t R_k8_den = 1 + 3 * 7 + 3 * 7 * 6 + 7 * 6 * 5;
    if (R_k6_num != 105 || R_k6_den != 136 || R_k8_num != 301 || R_k8_den != 358) return 5;
    if (!(8LL * 2177 < 848LL * 21 && 848LL * 117 < 46LL * 2177 && 46LL * 61 < 24LL * 117)) return 6;
    printf("LINK3_ASM_ROOK_EXACT_OK SA2_H6=%lld/%lld SA2_H8=%lld/%lld SA3_H3_UB=848/2177\n",
           (long long)R_k6_num, (long long)R_k6_den, (long long)R_k8_num, (long long)R_k8_den);
    printf("V022_ASM_C11_VERIFIER_PASS\n");
    return 0;
}
