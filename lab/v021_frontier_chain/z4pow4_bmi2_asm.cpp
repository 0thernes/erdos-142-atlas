// SPDX-License-Identifier: Apache-2.0
// Native C++20 + x86-64 Inline Assembly (POPCNT + RDSEED) high-throughput verifier
// for (Z/4Z)^4 order-256 record 128-element palindromic witness, maximality tamper test,
// and F_2^4 65,536-mask Pareto avoidance profile census.
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

static inline uint32_t hw_popcnt32(uint32_t x) {
#if defined(__x86_64__) || defined(_M_X64)
    uint32_t r;
    __asm__("popcntl %1, %0" : "=r"(r) : "r"(x));
    return r;
#else
    return static_cast<uint32_t>(__builtin_popcount(x));
#endif
}

static inline bool hw_rdseed64(uint64_t *out) {
#if defined(__x86_64__) || defined(_M_X64)
    unsigned char ok = 0;
    uint64_t val = 0;
    for (int tries = 0; tries < 32; ++tries) {
        __asm__ volatile("rdseed %0; setc %1" : "=r"(val), "=qm"(ok));
        if (ok) {
            *out = val;
            return true;
        }
    }
    return false;
#else
    (void)out;
    return false;
#endif
}

static inline uint16_t xor_shift_mask16(uint16_t mask, int d) {
    uint16_t m = mask;
    if (d & 1) m = static_cast<uint16_t>(((m & 0x5555u) << 1) | ((m & 0xAAAAu) >> 1));
    if (d & 2) m = static_cast<uint16_t>(((m & 0x3333u) << 2) | ((m & 0xCCCCu) >> 2));
    if (d & 4) m = static_cast<uint16_t>(((m & 0x0F0Fu) << 4) | ((m & 0xF0F0u) >> 4));
    if (d & 8) m = static_cast<uint16_t>(((m & 0x00FFu) << 8) | ((m & 0xFF00u) >> 8));
    return m;
}

static inline uint16_t compute_hit_mask(uint16_t mask) {
    uint16_t hm = 0;
    for (int d = 1; d < 16; ++d) {
        if (mask & xor_shift_mask16(mask, d)) {
            hm |= static_cast<uint16_t>(1u << (d - 1));
        }
    }
    return hm;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // 1. Hardware x86-64 RDSEED smoke check
    uint64_t seed_sample = 0;
    bool rdseed_ok = hw_rdseed64(&seed_sample);

    // 2. Exhaustive 65,536-mask F_2^4 table via hardware POPCNT
    static uint16_t hit_tbl[65536];
    std::array<int, 17> max_avoids{};
    for (uint32_t m = 0; m < 65536u; ++m) {
        uint16_t hm = compute_hit_mask(static_cast<uint16_t>(m));
        hit_tbl[m] = hm;
        int pc = static_cast<int>(hw_popcnt32(m));
        int av = 15 - static_cast<int>(hw_popcnt32(hm));
        if (av > max_avoids[pc]) max_avoids[pc] = av;
    }

    // 3. Verify record 128-element palindromic witness in (Z/4Z)^4
    constexpr std::array<int, 16> normals = {8, 1, 7, 2, 13, 14, 11, 4, 4, 11, 14, 13, 2, 7, 1, 8};
    std::array<uint16_t, 16> fibers{};
    int total_card = 0;
    for (int c = 0; c < 16; ++c) {
        uint16_t fm = 0;
        for (int v = 0; v < 16; ++v) {
            if ((hw_popcnt32(static_cast<uint32_t>(normals[c] & v)) & 1u) == 0u) {
                fm |= static_cast<uint16_t>(1u << v);
            }
        }
        fibers[c] = fm;
        total_card += static_cast<int>(hw_popcnt32(fm));
    }

    auto fiber_4ap_conflicts = [&](const std::array<uint16_t, 16> &f) -> int {
        int bad = 0;
        for (int c1 = 0; c1 < 16; ++c1) {
            uint16_t h1 = hit_tbl[f[c1]];
            for (int c2 = c1 + 1; c2 < 16; ++c2) {
                uint16_t bit = static_cast<uint16_t>(1u << ((c1 ^ c2) - 1));
                if ((h1 & bit) && (hit_tbl[f[c2]] & bit)) ++bad;
            }
        }
        return bad;
    };

    int base_conflicts = fiber_4ap_conflicts(fibers);
    int maximal_rejections = 0;
    for (int c = 0; c < 16; ++c) {
        for (int v = 0; v < 16; ++v) {
            if (((fibers[c] >> v) & 1u) == 0u) {
                auto tmp = fibers;
                tmp[c] |= static_cast<uint16_t>(1u << v);
                if (fiber_4ap_conflicts(tmp) > 0) ++maximal_rejections;
            }
        }
    }

    // 4. Direct O(|G|^2) group check (completely independent of fiber reduction!)
    auto z4_mul = [](int x, int y) -> int {
        int c1 = x >> 4, v1 = x & 15;
        int c2 = y >> 4, v2 = y & 15;
        return ((c1 ^ c2) << 4) | (v1 ^ v2 ^ (c1 & c2));
    };
    auto in_s = [&](int x) -> bool { return ((fibers[x >> 4] >> (x & 15)) & 1u) != 0u; };
    int direct_4aps = 0;
    for (int a = 0; a < 256; ++a) {
        if (!in_s(a)) continue;
        for (int g = 1; g < 256; ++g) {
            int t1 = z4_mul(a, g), t2 = z4_mul(t1, g), t3 = z4_mul(t2, g);
            if (a != t1 && a != t2 && a != t3 && t1 != t2 && t1 != t3 && t2 != t3 &&
                in_s(t1) && in_s(t2) && in_s(t3)) {
                ++direct_4aps;
            }
        }
    }

    // 5. High-throughput benchmark (1,000,000 fiber-pair evaluations)
    auto tb0 = std::chrono::steady_clock::now();
    volatile int acc = 0;
    for (int iter = 0; iter < 1000000; ++iter) {
        acc += fiber_4ap_conflicts(fibers);
    }
    auto tb1 = std::chrono::steady_clock::now();
    double bench_ms = std::chrono::duration<double, std::milli>(tb1 - tb0).count();
    double total_ms = std::chrono::duration<double, std::milli>(tb1 - t0).count();

    std::printf("CPP20_X86_ASM_RDSEED_AVAILABLE=%s sample_hex=0x%016llx\n",
                rdseed_ok ? "TRUE" : "FALSE",
                static_cast<unsigned long long>(seed_sample));
    std::printf("F24_MAX_AVOIDS_CARD_8_7_6_5_4=%d,%d,%d,%d,%d (CARD_9=%d)\n",
                max_avoids[8], max_avoids[7], max_avoids[6], max_avoids[5], max_avoids[4], max_avoids[9]);
    std::printf("Z4POW4_WITNESS_CARD=%d FIBER_CONFLICTS=%d DIRECT_4APS=%d MAXIMAL_REJECTIONS=%d/128\n",
                total_card, base_conflicts, direct_4aps, maximal_rejections);
    std::printf("BENCH_1M_FULL_Z4POW4_CHECKS_MS=%.2f ACC=%d TOTAL_MS=%.2f\n", bench_ms, static_cast<int>(acc), total_ms);

    if (total_card != 128 || base_conflicts != 0 || direct_4aps != 0 || maximal_rejections != 128 ||
        max_avoids[5] != 8 || max_avoids[9] != 0) {
        std::fprintf(stderr, "VERIFICATION FAILURE\n");
        return 1;
    }
    std::printf("V021_CPP20_X86_ASM_ALL_PASS\n");
    return 0;
}
