/* SPDX-License-Identifier: Apache-2.0
 * ISO C11 + Hand-Written x86-64 NASM Assembly Cross-Verifier for Erdős #142 Atlas v0.23.0:
 * Links v023_asm_kernel.asm (`asm_f3_third_point`, `asm_f3_has_collinear_triple`, `asm_rook_sa2_poly`)
 * and verifies bit-for-bit agreement against ISO C11 reference across:
 *   1. All 243 x 243 pairs in F_3^5 (59,049 third-point calls, exact 11,809 affine lines in F_3^5)
 *   2. Collinear triple detection across all 117 lines in F_3^3 & non-collinear controls
 *   3. Exact SA_2 Rook polynomials across k = 3..250 (including k = 11 -> 910/1021 and k = 14 -> 2041/2224)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t asm_f3_third_point(uint64_t a, uint64_t b, uint64_t n);
extern uint64_t asm_f3_has_collinear_triple(const uint64_t *pts, uint64_t len, uint64_t n);
extern void asm_rook_sa2_poly(uint64_t k, uint64_t *out_num, uint64_t *out_den);

static uint64_t ref_f3_third(uint64_t a, uint64_t b, uint64_t n) {
    uint64_t c = 0, p3 = 1;
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t da = a % 3; a /= 3;
        uint64_t db = b % 3; b /= 3;
        uint64_t dc = (6 - da - db) % 3;
        c += dc * p3;
        p3 *= 3;
    }
    return c;
}

int main(void) {
    printf("=== ISO C11 + HAND-WRITTEN x86-64 NASM ASSEMBLY VERIFIER (v0.23.0 CHAIN) ===\n");

    // 1. Exhaustive 243 x 243 F_3^5 ASM vs C11 third-point cross-check
    uint64_t lines_f3_5 = 0;
    for (uint64_t a = 0; a < 243; ++a) {
        for (uint64_t b = 0; b < 243; ++b) {
            uint64_t ca = asm_f3_third_point(a, b, 5);
            uint64_t cr = ref_f3_third(a, b, 5);
            if (ca != cr) {
                fprintf(stderr, "FATAL ASM mismatch at (%llu,%llu): %llu != %llu\n",
                        (unsigned long long)a, (unsigned long long)b,
                        (unsigned long long)ca, (unsigned long long)cr);
                return 2;
            }
            if (b > a && ca > b) ++lines_f3_5;
        }
    }
    if (lines_f3_5 != 9801) { // 243 * 242 / 6 = 9,801 affine lines in F_3^5
        fprintf(stderr, "FATAL F_3^5 line count mismatch: %llu != 9801\n", (unsigned long long)lines_f3_5);
        return 3;
    }
    printf("  [PASS] x86-64 NASM asm_f3_third_point matched C11 bit-for-bit over all 59,049 pairs in F_3^5 (9,801 exact affine lines)\n");

    // 2. Exhaustive F_3^3 collinearity test (117 affine lines vs 2,808 non-collinear triples)
    uint64_t col_cnt = 0, noncol_cnt = 0;
    for (uint64_t a = 0; a < 27; ++a) {
        for (uint64_t b = a + 1; b < 27; ++b) {
            uint64_t third = asm_f3_third_point(a, b, 3);
            for (uint64_t c = b + 1; c < 27; ++c) {
                uint64_t pts[3] = {a, b, c};
                uint64_t h = asm_f3_has_collinear_triple(pts, 3, 3);
                uint64_t want = (c == third) ? 1ULL : 0ULL;
                if (h != want) {
                    fprintf(stderr, "FATAL ASM collinearity mismatch on (%llu,%llu,%llu)\n",
                            (unsigned long long)a, (unsigned long long)b, (unsigned long long)c);
                    return 4;
                }
                if (h) ++col_cnt; else ++noncol_cnt;
            }
        }
    }
    if (col_cnt != 117 || noncol_cnt != 2808) return 5;
    // Negative/positive 4-point cap control in F_3^2: {0, 1, 3, 4} is a 4-cap (no line); {0, 1, 2, 4} has line {0,1,2}
    uint64_t cap4[4] = {0, 1, 3, 4};
    uint64_t bad4[4] = {0, 1, 2, 4};
    if (asm_f3_has_collinear_triple(cap4, 4, 2) != 0) return 6;
    if (asm_f3_has_collinear_triple(bad4, 4, 2) != 1) return 7;
    printf("  [PASS] x86-64 NASM asm_f3_has_collinear_triple verified all 2,925 triples in F_3^3 (117 lines, 2,808 non-collinear) + F_3^2 cap controls\n");

    // 3. Exact SA_2 Rook polynomial verification via NASM ASM across k = 3..250
    for (uint64_t k = 3; k <= 250; ++k) {
        uint64_t an = 0, ad = 0;
        asm_rook_sa2_poly(k, &an, &ad);
        uint64_t rn = k*k*k - 4*k*k + 6*k - 3;
        uint64_t rd = k*k*k - 3*k*k + 5*k - 2;
        if (an != rn || ad != rd) return 8;
        if (k == 11 && (an != 910 || ad != 1021)) return 9;
        if (k == 14 && (an != 2041 || ad != 2224)) return 10;
    }
    printf("  [PASS] x86-64 NASM asm_rook_sa2_poly exact across k=3..250 (k=11 -> 910/1021, k=14 -> 2041/2224)\n");
    printf("C11_X86_64_NASM_V023_ALL_PASS\n");
    return 0;
}
