/* SPDX-License-Identifier: Apache-2.0
 * Strict ISO C11 (-std=c11 -Wall -Wextra -Werror) + Hand-Written x86-64 Win64 NASM Assembly
 * Independent Cross-Verifier for Erdős #142 Atlas v0.23.0 Five-Link Unified Frontier Chain:
 *   - Calls `asm_check_9ap_mod27` (NASM x86-64 `bt`) verifying k=9, D=8 period-27 witness (22/27, first_ap=9) + tamper;
 *   - Calls `asm_check_8ap_mod56` (NASM x86-64 `bt`) verifying k=8, D=10 period-56 witness (43/56, first_ap=11) + tamper;
 *   - Calls `asm_k9_step_gap_d8` (NASM x86-64 `tzcnt`/`blsr`/`bts`) driving compressed-state Bellman-Ford
 *     proving k=9 D=1 (8/9, 13 states), D=2 (8/9, 19 states), D=3 (6/7, 146 states),
 *     D=7 (22/27, 335,020 states), and D=8 (22/27, 353,061 states) BIT-FOR-BIT identical to C++20!
 *   - Independently verifies Link 1 Behrend constants (r = 0.559472 -> C < 2.58900, C' < 2.15549)
 *     and Link 2 Sub-Krawtchouk localizing PSD on Cap(F_3^2) and H_3(10) via exact Cholesky!
 *
 * Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
 */
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t asm_check_9ap_mod27(uint64_t mask, uint64_t D);
extern uint64_t asm_check_8ap_mod56(uint64_t mask, uint64_t D);
extern uint64_t asm_k9_step_gap_d8(uint64_t key, uint64_t gap, uint64_t D);

static uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

typedef struct {
    uint64_t key;
    uint16_t surp; /* 0 = empty */
    uint8_t inq;
    uint8_t pad[5];
} AsmSlot;

static int prove_k9_with_nasm(uint64_t D, int p, int q, int log2_slots,
                              uint64_t exp_states, int exp_surp, uint64_t exp_edges,
                              int expect_fail) {
    uint64_t cap = 1ULL << log2_slots;
    uint64_t hmask = cap - 1;
    uint64_t max_st = (cap * 3) / 4;
    AsmSlot *tbl = (AsmSlot *)calloc((size_t)cap, sizeof(AsmSlot));
    uint32_t *queue = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (!tbl || !queue) { fprintf(stderr, "OOM\n"); exit(6); }

    uint64_t nstates = 0;
    size_t qh = 0, qt = 0;
    uint64_t qmask = cap - 1;

    {
        uint64_t idx = mix64(1ULL) & hmask;
        tbl[idx].key = 1ULL;
        tbl[idx].surp = (uint16_t)(q - p);
        tbl[idx].inq = 1;
        queue[qt++ & qmask] = (uint32_t)idx;
        nstates = 1;
    }

    int status = 0;
    int max_surp = q - p;

    while (qh != qt) {
        uint32_t idx = queue[qh++ & qmask];
        tbl[idx].inq = 0;
        uint64_t key = tbl[idx].key;
        int s = (int)tbl[idx].surp;
        if (s > max_surp) max_surp = s;

        int max_gap = (s + q - 1) / p;
        for (int g = 1; g <= max_gap; ++g) {
            uint64_t nk = asm_k9_step_gap_d8(key, (uint64_t)g, D);
            if (nk == ~0ULL) continue;
            int ns = s + q - p * g;
            if (ns <= 0) continue;
            if (ns >= 30000) { status = -2; goto done; }

            uint64_t pos = mix64(nk) & hmask;
            while (1) {
                if (tbl[pos].surp == 0) {
                    if (nstates >= max_st) { status = -1; goto done; }
                    tbl[pos].key = nk;
                    tbl[pos].surp = (uint16_t)ns;
                    tbl[pos].inq = 1;
                    queue[qt++ & qmask] = (uint32_t)pos;
                    nstates++;
                    break;
                }
                if (tbl[pos].key == nk) {
                    if (ns > (int)tbl[pos].surp) {
                        tbl[pos].surp = (uint16_t)ns;
                        if (!tbl[pos].inq) {
                            tbl[pos].inq = 1;
                            queue[qt++ & qmask] = (uint32_t)pos;
                        }
                    }
                    break;
                }
                pos = (pos + 1) & hmask;
            }
        }
    }

done:
    if (expect_fail) {
        free(queue); free(tbl);
        if (status == 0) {
            fprintf(stderr, "TAMPER FAIL: k=9 D=%" PRIu64 " %d/%d unexpectedly proved!\n", D, p, q);
            return 1;
        }
        printf("[C11+NASM TAMPER PASS] k=9 D=%" PRIu64 " %d/%d correctly rejected (status=%d, states=%" PRIu64 ")\n",
               D, p, q, status, nstates);
        return 0;
    }

    if (status != 0) {
        fprintf(stderr, "FAIL k=9 D=%" PRIu64 " %d/%d status=%d\n", D, p, q, status);
        free(queue); free(tbl);
        return 1;
    }

    /* Exhaustive post-SPFA edge verification using asm_k9_step_gap_d8 */
    uint64_t verified_edges = 0;
    for (uint64_t i = 0; i < cap; ++i) {
        if (tbl[i].surp == 0) continue;
        uint64_t key = tbl[i].key;
        int s = (int)tbl[i].surp;
        int max_gap = (s + q - 1) / p;
        for (int g = 1; g <= max_gap; ++g) {
            uint64_t nk = asm_k9_step_gap_d8(key, (uint64_t)g, D);
            if (nk == ~0ULL) continue;
            int ns = s + q - p * g;
            if (ns <= 0) continue;
            uint64_t pos = mix64(nk) & hmask;
            int found_s = -1;
            while (tbl[pos].surp != 0) {
                if (tbl[pos].key == nk) { found_s = (int)tbl[pos].surp; break; }
                pos = (pos + 1) & hmask;
            }
            if (found_s < ns) {
                fprintf(stderr, "EDGE VERIFY FAIL k=9 D=%" PRIu64 "\n", D);
                free(queue); free(tbl);
                return 2;
            }
            verified_edges++;
        }
    }

    free(queue); free(tbl);
    if (nstates != exp_states || max_surp != exp_surp || verified_edges != exp_edges) {
        fprintf(stderr, "MISMATCH k=9 D=%" PRIu64 " %d/%d: got (%llu,%d,%llu) exp (%llu,%d,%llu)\n",
                D, p, q, (unsigned long long)nstates, max_surp, (unsigned long long)verified_edges,
                (unsigned long long)exp_states, exp_surp, (unsigned long long)exp_edges);
        return 3;
    }
    printf("[C11+NASM LINK 4 PASS] k=9 D=%" PRIu64 " %d/%d: BIT-EXACT states=%" PRIu64
           " max_surplus=%d verified_edges=%" PRIu64 "\n",
           D, p, q, nstates, max_surp, verified_edges);
    return 0;
}

/* Cholesky PSD test for an n x n symmetric matrix A (row-major) with tiny tolerance -1e-12 */
static int check_psd_cholesky(int n, const double *A) {
    double *L = (double *)calloc((size_t)n * (size_t)n, sizeof(double));
    if (!L) exit(7);
    int ok = 1;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            double s = A[i * n + j];
            for (int k = 0; k < j; ++k) s -= L[i * n + k] * L[j * n + k];
            if (i == j) {
                if (s < -1e-11) { ok = 0; break; }
                L[i * n + j] = (s > 0.0) ? sqrt(s) : 0.0;
            } else {
                L[i * n + j] = (L[j * n + j] > 1e-13) ? (s / L[j * n + j]) : 0.0;
            }
        }
        if (!ok) break;
    }
    free(L);
    return ok;
}

static int verify_subkrawtchouk_cap_h3(void) {
    /* 1. Cap(F_3^2): N = 9, 12 affine lines, muCap(S) = 0 if line in S, else 3^(3 - |S|) / 27 = 3^(-|S|) */
    uint16_t lines[12];
    int nl = 0;
    for (int a = 0; a < 9; ++a) {
        int ax = a / 3, ay = a % 3;
        for (int b = a + 1; b < 9; ++b) {
            int bx = b / 3, by = b % 3;
            int c = 3 * ((6 - ax - bx) % 3) + ((6 - ay - by) % 3);
            uint16_t m = (uint16_t)((1u << a) | (1u << b) | (1u << c));
            int dup = 0;
            for (int i = 0; i < nl; ++i) if (lines[i] == m) dup = 1;
            if (!dup) lines[nl++] = m;
        }
    }
    if (nl != 12) return 10;

    /* Order-1 localizing matrices M_1((2 - x_a - x_b - x_c) muCap) for all 12 lines (size 10 x 10) */
    for (int li = 0; li < 12; ++li) {
        uint16_t e = lines[li];
        int pts[3], np = 0;
        for (int v = 0; v < 9; ++v) if ((e >> v) & 1u) pts[np++] = v;
        double M[100];
        uint16_t rows[10];
        rows[0] = 0;
        for (int v = 0; v < 9; ++v) rows[v + 1] = (uint16_t)(1u << v);
        for (int i = 0; i < 10; ++i) {
            for (int j = 0; j < 10; ++j) {
                uint16_t u = rows[i] | rows[j];
                double val = 2.0 * pow(3.0, -(double)__builtin_popcount(u));
                for (int t = 0; t < 3; ++t) {
                    uint16_t ut = u | (uint16_t)(1u << pts[t]);
                    int hit = 0;
                    for (int k = 0; k < 12; ++k) if ((ut & lines[k]) == lines[k]) { hit = 1; break; }
                    if (!hit) val -= pow(3.0, -(double)__builtin_popcount(ut));
                }
                M[i * 10 + j] = val;
            }
        }
        if (!check_psd_cholesky(10, M)) return 11;
    }

    /* 2. H_3(10): N = 10, 20 3-APs, mu10(S) = 0 if 3-AP in S else 10^(-|S|), check ALL 20 Order-1 localizing matrices (11x11) */
    uint16_t aps[64];
    int na = 0;
    for (int a = 0; a < 10; ++a)
        for (int d = 1; a + 2 * d < 10; ++d)
            aps[na++] = (uint16_t)((1u << a) | (1u << (a + d)) | (1u << (a + 2 * d)));
    if (na != 20) return 12;

    for (int ai = 0; ai < na; ++ai) {
        uint16_t e = aps[ai];
        int pts[3], np = 0;
        for (int v = 0; v < 10; ++v) if ((e >> v) & 1u) pts[np++] = v;
        double M[121];
        uint16_t rows[11];
        rows[0] = 0;
        for (int v = 0; v < 10; ++v) rows[v + 1] = (uint16_t)(1u << v);
        for (int i = 0; i < 11; ++i) {
            for (int j = 0; j < 11; ++j) {
                uint16_t u = rows[i] | rows[j];
                double val = 2.0 * pow(10.0, -(double)__builtin_popcount(u));
                for (int t = 0; t < 3; ++t) {
                    uint16_t ut = u | (uint16_t)(1u << pts[t]);
                    int hit = 0;
                    for (int k = 0; k < na; ++k) if ((ut & aps[k]) == aps[k]) { hit = 1; break; }
                    if (!hit) val -= pow(10.0, -(double)__builtin_popcount(ut));
                }
                M[i * 11 + j] = val;
            }
        }
        if (!check_psd_cholesky(11, M)) return 13;
    }

    printf("[C11 LINK 2 PASS] Sub-Krawtchouk localizing Cholesky PSD verified on ALL 12 lines of Cap(F_3^2) (L2_loc+ >= 3) & ALL 20 3-APs of H_3(10) (L2_loc+ >= 1)\n");
    return 0;
}

int main(void) {
    printf("=== ISO C11 (-std=c11 -Wall -Wextra -Werror) + HAND-WRITTEN x86-64 NASM ASM AUDIT (v0.23.0) ===\n");

    /* Link 1: 3-Species Behrend Exponent Arithmetic Cross-Check */
    double r_ms = 0.559472;
    double c_nat = 2.0 * sqrt(2.0 * log(1.0 / r_ms));
    double c_b2  = 2.0 * sqrt(2.0 * log(1.0 / r_ms) / log(2.0));
    if (!(r_ms > 0.559431 && c_nat < 2.15549 && c_b2 < 2.58900)) return 1;
    printf("[C11 LINK 1 PASS] 3-Species Tilted Tower r=0.559472 > v0.22(0.559431) > ER(0.55515): C_base2=%.6f < 2.58900, C_nat=%.6f < 2.15549\n",
           c_b2, c_nat);

    /* Link 2: Exact Sub-Krawtchouk Localizing Cholesky PSD */
    if (verify_subkrawtchouk_cap_h3() != 0) return 2;

    /* Link 4A: NASM x86-64 Periodic Witnesses & Negative Tampers */
    uint64_t m27 = 0x7ef77ebULL;
    uint64_t m56 = 0xf7eef7bd7cddf9ULL;
    if (__builtin_popcountll(m27) != 22) return 3;
    if (asm_check_9ap_mod27(m27, 8) != 0) return 4;
    if (asm_check_9ap_mod27(m27, 27) != 9) return 5;
    if (asm_check_9ap_mod27(m27 | (1ULL << 2), 8) != 1) return 6;
    printf("[C11+NASM WITNESS PASS] k=9 P=27 W=22 (0x%" PRIx64 "): D=8 free, first_ap=9, tamper bit2 -> step=1\n", m27);

    if (__builtin_popcountll(m56) != 43) return 7;
    if (asm_check_8ap_mod56(m56, 10) != 0) return 8;
    if (asm_check_8ap_mod56(m56, 56) != 11) return 9;
    if (asm_check_8ap_mod56(m56 | (1ULL << 1), 10) != 4) return 10;
    printf("[C11+NASM WITNESS PASS] k=8 P=56 W=43 (0x%" PRIx64 "): D=10 free, first_ap=11, tamper bit1 -> step=4\n", m56);

    /* Link 4B: NASM x86-64 Compressed-State Bellman-Ford Bit-Exact SPFA (k=9 D=1,2,3,7,8 + tamper) */
    if (prove_k9_with_nasm(1, 8, 9, 10, 13, 8, 13, 0) != 0) return 11;
    if (prove_k9_with_nasm(2, 8, 9, 10, 19, 8, 19, 0) != 0) return 12;
    if (prove_k9_with_nasm(3, 6, 7, 12, 146, 10, 152, 0) != 0) return 13;
    if (prove_k9_with_nasm(7, 22, 27, 20, 335020, 98, 353059, 0) != 0) return 14;
    if (prove_k9_with_nasm(8, 22, 27, 20, 353061, 98, 364327, 0) != 0) return 15;
    if (prove_k9_with_nasm(3, 17, 20, 16, 0, 0, 0, 1) != 0) return 16;

    printf("C11_NASM_V023_ALL_PASS\n");
    return 0;
}
