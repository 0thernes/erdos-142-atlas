/* SPDX-License-Identifier: Apache-2.0
 * Strict ISO C11 (-std=c11 -Wall -Wextra -Werror) + Hand-Written x86-64 Win64 NASM Assembly
 * Independent Cross-Verifier for Erdős #142 Atlas AG26 Four-Link Universal Frontier Chain.
 * Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t asm_check_10ap_modP(uint64_t mask, uint64_t P, uint64_t D);
extern uint64_t asm_has_10ap_end(uint64_t nm, uint64_t D);
extern uint64_t asm_popcnt64(uint64_t x);

static uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

typedef struct {
    uint64_t key;
    uint16_t phi;
    uint8_t inq;
    uint8_t used;
    uint32_t pad;
} Slot;

static int run_bf_k10_asm(uint64_t D, int p, int q, int exp_states, int exp_maxphi, int expect_fail) {
    uint64_t W = 9 * D + 1;
    uint64_t mask_lim = (1ULL << W) - 1ULL;
    uint64_t cap = 1ULL << 15;
    uint64_t hmask = cap - 1;
    Slot *tbl = (Slot *)calloc((size_t)cap, sizeof(Slot));
    uint32_t *que = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (!tbl || !que) return 10;

    uint32_t qh = 0, qt = 0;
    uint64_t nstates = 0;
    uint64_t h0 = mix64(1ULL) & hmask;
    tbl[h0].key = 1ULL;
    tbl[h0].phi = (uint16_t)(q - p);
    tbl[h0].inq = 1;
    tbl[h0].used = 1;
    que[qt++] = (uint32_t)h0;
    nstates = 1;

    int diverged = 0;
    while (qh != qt) {
        uint32_t idx = que[qh++];
        if (qh == cap) qh = 0;
        tbl[idx].inq = 0;
        uint64_t key = tbl[idx].key;
        int v = (int)tbl[idx].phi;
        for (uint64_t g = 1; v + q > p * (int)g; ++g) {
            uint64_t nm = ((key << g) | 1ULL) & mask_lim;
            if (asm_has_10ap_end(nm, D)) continue;
            int nv = v + q - p * (int)g;
            if (nv > 400 || nstates > 8000) { diverged = 1; break; }
            uint64_t h = mix64(nm) & hmask;
            while (tbl[h].used && tbl[h].key != nm) h = (h + 1) & hmask;
            if (!tbl[h].used) {
                tbl[h].used = 1;
                tbl[h].key = nm;
                tbl[h].phi = (uint16_t)nv;
                tbl[h].inq = 1;
                que[qt++] = (uint32_t)h;
                if (qt == cap) qt = 0;
                nstates++;
            } else if (nv > (int)tbl[h].phi) {
                tbl[h].phi = (uint16_t)nv;
                if (!tbl[h].inq) {
                    tbl[h].inq = 1;
                    que[qt++] = (uint32_t)h;
                    if (qt == cap) qt = 0;
                }
            }
        }
        if (diverged) break;
    }

    int maxphi = 0;
    for (uint64_t i = 0; i < cap; ++i)
        if (tbl[i].used && (int)tbl[i].phi > maxphi) maxphi = (int)tbl[i].phi;
    free(tbl);
    free(que);

    if (expect_fail) {
        if (!diverged) return 20;
        printf("  NASM_BF k=10 D=%" PRIu64 " %d/%d TAMPER: REJECTED cleanly (diverged)\n", D, p, q);
        return 0;
    }
    if (diverged || (int)nstates != exp_states || maxphi != exp_maxphi) return 21;
    printf("  NASM_BF k=10 D=%" PRIu64 " %d/%d: VERIFIED states=%" PRIu64 " max_phi=%d\n", D, p, q, nstates, maxphi);
    return 0;
}

int main(void) {
    printf("=== ISO C11 (-Werror) + x86-64 WIN64 NASM ASSEMBLY AG26 VERIFIER ===\n");
    uint64_t m23 = 7331775ULL;
    uint64_t m30 = 535820799ULL;
    uint64_t m7  = 126ULL; /* 2^7 - 2 = 6 ones */

    if (asm_popcnt64(m23) != 20 || asm_check_10ap_modP(m23, 23, 3) != 0 || asm_check_10ap_modP(m23, 23, 4) != 4)
        return 1;
    printf("  NASM_MOD23: weight=%" PRIu64 "/23 D3=0 first_ap=%" PRIu64 " PASS\n",
           asm_popcnt64(m23), asm_check_10ap_modP(m23, 23, 4));

    if (asm_popcnt64(m30) != 26 || asm_check_10ap_modP(m30, 30, 4) != 0 || asm_check_10ap_modP(m30, 30, 5) != 5)
        return 2;
    printf("  NASM_MOD30: weight=%" PRIu64 "/30 D4=0 first_ap=%" PRIu64 " PASS\n",
           asm_popcnt64(m30), asm_check_10ap_modP(m30, 30, 5));

    if (asm_popcnt64(m7) != 6 || asm_check_10ap_modP(m7, 7, 6) != 0 || asm_check_10ap_modP(m7, 7, 7) != 7)
        return 3;
    printf("  NASM_MOD7:  weight=%" PRIu64 "/7  D6=0 first_ap=%" PRIu64 " PASS\n",
           asm_popcnt64(m7), asm_check_10ap_modP(m7, 7, 7));

    /* Exhaustive period-15 impossibility via NASM */
    uint64_t best15 = 0;
    for (uint64_t m = 0; m < (1ULL << 15); ++m) {
        uint64_t w = asm_popcnt64(m);
        if (w > best15 && asm_check_10ap_modP(m, 15, 4) == 0) best15 = w;
    }
    if (best15 != 12) return 4;
    printf("  NASM_MOD15_EXHAUSTIVE: max_weight=%" PRIu64 "/15 < 13/15 (forced double-period-30 confirmed)\n", best15);

    if (run_bf_k10_asm(3, 20, 23, 481, 38, 0) != 0) return 5;
    if (run_bf_k10_asm(3, 19, 22, 0, 0, 1) != 0) return 6;
    if (run_bf_k10_asm(4, 13, 15, 668, 26, 0) != 0) return 7;
    if (run_bf_k10_asm(4, 6, 7, 0, 0, 1) != 0) return 8;
    if (run_bf_k10_asm(5, 6, 7, 1950, 14, 0) != 0) return 9;

    printf("C11_NASM_AG26_ALL_PASS\n");
    return 0;
}
