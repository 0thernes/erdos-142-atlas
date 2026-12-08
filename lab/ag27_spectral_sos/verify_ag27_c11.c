/* SPDX-License-Identifier: Apache-2.0
 * ISO C11 + Inline x86-64 ASM Independent Verifier for AG27 / Paper 19
 * Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

static inline uint64_t c11_asm_popcnt(uint64_t x) {
#if defined(__x86_64__) || defined(_M_X64)
    uint64_t out;
    __asm__("popcntq %1, %0" : "=r"(out) : "r"(x));
    return out;
#else
    return (uint64_t)__builtin_popcountll(x);
#endif
}

typedef struct { uint8_t p1, p2, p3, b1; } FiberSpec;

static const FiberSpec FIBER_SPEC_428[32] = {
    {21,  0,  0, 1}, { 2, 24,  0, 0}, { 7, 25,  0, 0}, {28,  0,  0, 1},
    {11,  0,  0, 1}, {30,  0,  0, 1}, {15,  0,  0, 1}, {26,  0,  0, 1},
    {13,  0,  0, 1}, { 2,  4, 16, 0}, { 7,  8, 16, 0}, {16,  0,  0, 1},
    { 2,  0,  0, 1}, { 3,  0,  0, 1}, { 6,  0,  0, 1}, { 3,  4,  0, 0},
    { 4,  0,  0, 1}, { 3,  4, 24, 0}, { 2,  0,  0, 1}, { 1,  0,  0, 1},
    {19,  0,  0, 1}, {10,  0,  0, 1}, {23,  0,  0, 1}, {14,  0,  0, 1},
    {25,  0,  0, 1}, { 7, 18,  0, 0}, { 7,  8,  0, 0}, { 8,  0,  0, 1},
    { 4, 27,  0, 0}, {18,  0,  0, 1}, {27,  0,  0, 1}, {22,  0,  0, 1}
};

static inline uint8_t parity_dot(uint8_t x, uint8_t y) {
    return (uint8_t)(c11_asm_popcnt((uint64_t)(x & y)) & 1ULL);
}

static inline uint32_t z4_add5(uint32_t a, uint32_t b) {
    uint32_t c1 = a >> 5, v1 = a & 31u;
    uint32_t c2 = b >> 5, v2 = b & 31u;
    return ((c1 ^ c2) << 5) | ((v1 ^ v2) ^ (c1 & c2));
}

int main(void) {
    uint8_t S[1024] = {0};
    int card = 0;
    for (uint32_t c = 0; c < 32; ++c) {
        FiberSpec sp = FIBER_SPEC_428[c];
        for (uint32_t v = 0; v < 32; ++v) {
            uint8_t ok = (parity_dot(sp.p1, (uint8_t)v) == sp.b1) &&
                         !parity_dot(sp.p2, (uint8_t)v) &&
                         !parity_dot(sp.p3, (uint8_t)v);
            S[(c << 5) | v] = ok;
            card += ok;
        }
    }
    assert(card == 428);
    for (uint32_t a = 0; a < 1024; ++a) {
        if (!S[a]) continue;
        for (uint32_t g = 1; g < 1024; ++g) {
            uint32_t a1 = z4_add5(a, g);
            if (!S[a1]) continue;
            uint32_t a2 = z4_add5(a1, g);
            if (a2 == a || !S[a2]) continue;
            uint32_t a3 = z4_add5(a2, g);
            assert(!S[a3]);
        }
    }

    /* Folded 7-cube Q_7 Walsh-Hoffman Parseval check */
    static const uint8_t gens[7] = {1, 2, 4, 8, 16, 32, 63};
    uint8_t W[64] = {0};
    int w_card = 0;
    for (uint32_t x = 0; x < 64; ++x) {
        uint64_t pc = c11_asm_popcnt(x);
        if (pc == 0 || pc == 2 || pc == 5) { W[x] = 1; w_card++; }
    }
    assert(w_card == 22);
    int64_t parseval = 0, weighted = 0;
    for (uint32_t chi = 0; chi < 64; ++chi) {
        int64_t hat = 0, schi = 0;
        for (uint32_t x = 0; x < 64; ++x) if (W[x]) hat += parity_dot((uint8_t)chi, (uint8_t)x) ? -1 : 1;
        for (int i = 0; i < 7; ++i) schi += parity_dot((uint8_t)chi, gens[i]) ? -1 : 1;
        parseval += hat * hat;
        weighted += schi * hat * hat;
    }
    assert(parseval == 64 * 22 && weighted == 0);

    /* Macroscopic collapse exact integers */
    uint64_t u6 = 49ULL * 32ULL + (64ULL - 49ULL) * ((5ULL * 64ULL) / 12ULL);
    uint64_t u7 = 64ULL * 64ULL + (128ULL - 64ULL) * ((5ULL * 128ULL) / 12ULL);
    uint64_t u10 = 121ULL * 512ULL + (1024ULL - 121ULL) * ((9ULL * 1024ULL) / 20ULL);
    assert(u6 == 1958 && u7 == 7488 && u10 == 477332);

    printf("=== ISO C11 + x86-64 popcntq ASM AG27 AUDIT: PASS ===\n");
    printf("  (Z/4Z)^5 428 witness verified (card=%d, 0 4-APs); Folded 7-cube Q_7 (card=%d, Parseval=%lld, weighted=%lld)\n",
           card, w_card, (long long)parseval, (long long)weighted);
    printf("  Macroscopic collapse: n=6->%llu, n=7->%llu, n=10->%llu\n",
           (unsigned long long)u6, (unsigned long long)u7, (unsigned long long)u10);
    return 0;
}
