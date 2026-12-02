// SPDX-License-Identifier: Apache-2.0
// Multi-k Checkpointed Positive-Prefix Certificate Engine with x86-64 BMI2/TZCNT Inline Assembly.
// Supports:
//   k = 3 (D <= 63): 16-byte compressed (recent_64, blocked_64) state, 4-cycle branchless update!
//   k = 4 (D <= 31): 16-byte compressed (recent_64, blocked_32) state with hardware x86-64 `pext` ASM!
//   k = 5 (D <= 32): 24-byte compressed (recent_128, blocked_32) state with hardware `tzcnt`/`blsr`!
//   k = 6 (D <= 25): 24-byte compressed (recent_128, blocked_32) state with hardware `tzcnt`/`blsr`!
//
// Compile (WinLibs GCC 16.1.0):
//   g++ -O3 -std=c++20 -march=native -mbmi2 -mpopcnt -Wall -Wextra dflow_checkpoint_asm.cpp -o dflow_checkpoint_asm.exe
#include <algorithm>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = unsigned __int128;

static constexpr u32 QUEUED_BIT = u32{1} << 31;
static constexpr u32 SCORE_MASK = QUEUED_BIT - 1;

static inline u64 mask64(int n) {
    if (n <= 0) return 0ULL;
    if (n >= 64) return ~0ULL;
    return (u64{1} << n) - 1ULL;
}

static inline u128 mask128(int n) {
    if (n <= 0) return u128{0};
    if (n >= 128) return ~u128{0};
    return (u128{1} << n) - u128{1};
}

// Portable reference even-bit extractor (bit i of result = bit 2i of w)
static inline u32 even_positions_portable(u64 w) {
    w &= 0x5555555555555555ULL;
    w = (w | (w >> 1)) & 0x3333333333333333ULL;
    w = (w | (w >> 2)) & 0x0f0f0f0f0f0f0f0fULL;
    w = (w | (w >> 4)) & 0x00ff00ff00ff00ffULL;
    w = (w | (w >> 8)) & 0x0000ffff0000ffffULL;
    return static_cast<u32>(w | (w >> 16));
}

// Hardware x86-64 BMI2 PEXT inline assembly extractor (single instruction, 3 cycles!)
static inline u32 even_positions_asm(u64 w) {
#if defined(__x86_64__) && defined(__BMI2__)
    u64 out;
    u64 m = 0x5555555555555555ULL;
    __asm__("pextq %2, %1, %0" : "=r"(out) : "r"(w), "r"(m));
    return static_cast<u32>(out);
#else
    return even_positions_portable(w);
#endif
}

// Hardware x86-64 TZCNT inline assembly
static inline int tzcnt64_asm(u64 w) {
#if defined(__x86_64__) && defined(__BMI__)
    u64 out;
    __asm__("tzcntq %1, %0" : "=r"(out) : "r"(w));
    return static_cast<int>(out);
#else
    return std::countr_zero(w);
#endif
}

static inline u64 mix64(u64 x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline u64 mix128_32(u128 r, u32 b) {
    u64 lo = static_cast<u64>(r);
    u64 hi = static_cast<u64>(r >> 64);
    return mix64(lo ^ (hi * 0x9e3779b97f4a7c15ULL) ^ (static_cast<u64>(b) * 0x517cc1b727220a95ULL));
}

// =========================================================================
// Generic Checkpointed Block-Transfer Engine
// =========================================================================
struct Result {
    bool proved = false;
    std::string reason;
    u32 checkpoints = 0;
    u32 peak = 0;
    u64 generated = 0;
    u64 checked = 0;
    u64 leaves = 0;
    double secs = 0.0;
};

// ---------------- k = 3 (D <= 63) ----------------
struct StateK3 { u64 recent; u64 blocked; u32 score; u32 pad; };

class EngineK3 {
    int D, p, q, firstDepth, blockDepth;
    u64 recentMask, blockedMask;
    u32 scoreBudget;
    u64 visitBudget;
    std::vector<StateK3> table;
    std::deque<u32> work;
    bool verifying = false;
    u32 count = 0, peak = 0;
    u64 generated = 0, checked = 0, leaves = 0;

    u32 find(u64 recent, u64 blocked) const {
        u32 sm = static_cast<u32>(table.size() - 1);
        u32 i = static_cast<u32>(mix64(recent ^ (blocked * 0x9e3779b97f4a7c15ULL))) & sm;
        while (table[i].score && (table[i].recent != recent || table[i].blocked != blocked))
            i = (i + 1) & sm;
        return i;
    }

    void checkpoint(u64 recent, u64 blocked, u32 score) {
        u32 j = find(recent, blocked);
        StateK3& e = table[j];
        if (verifying) {
            ++leaves;
            if ((e.score & SCORE_MASK) < score) throw std::logic_error("uncovered checkpoint k=3");
            return;
        }
        if (!e.score) {
            if (count >= (table.size() / 8) * 7) throw std::length_error("checkpoint_table");
            ++count;
            e = {recent, blocked, 0, 0};
        }
        if (score > (e.score & SCORE_MASK)) {
            if (!(e.score & QUEUED_BIT)) work.push_back(j);
            e.score = score | QUEUED_BIT;
        }
    }

    void walk(u64 recent, u64 blocked, u32 score, int depth) {
        if (verifying) {
            ++checked;
            if (score > peak) throw std::logic_error("intermediate score exceeds peak");
        } else {
            ++generated;
            if (generated > visitBudget) throw std::length_error("visit_budget");
            if (score > scoreBudget) throw std::length_error("score_budget");
            if (score > peak) peak = score;
        }
        if (depth == 0) { checkpoint(recent, blocked, score); return; }
        int maxGap = 1 + static_cast<int>(score - 1) / p;
        for (int g = 1; g <= maxGap; ++g) {
            if (g <= D && ((blocked >> (g - 1)) & 1ULL)) continue;
            u64 nrec = (1ULL | (g <= D ? (recent << g) : 0ULL)) & recentMask;
            u64 nblk = (g < D ? (blocked >> g) : 0ULL) | ((nrec >> 1) & blockedMask);
            walk(nrec, nblk, score + static_cast<u32>(q) - static_cast<u32>(p * g), depth - 1);
        }
    }

public:
    EngineK3(int D_, int p_, int q_, int f_, int b_, int bits_, u32 sbud, u64 vbud)
        : D(D_), p(p_), q(q_), firstDepth(f_), blockDepth(b_),
          recentMask(mask64(D_ + 1)), blockedMask(mask64(D_)),
          scoreBudget(sbud), visitBudget(vbud), table(u64{1} << bits_) {}

    void writeCert(const std::string& path) const {
        std::ofstream out(path, std::ios::binary | std::ios::trunc);
        out.write("AP3BLK64", 8);
        auto w32 = [&](u32 v) { out.write(reinterpret_cast<const char*>(&v), 4); };
        auto w64 = [&](u64 v) { out.write(reinterpret_cast<const char*>(&v), 8); };
        w32(D); w32(p); w32(q); w32(firstDepth); w32(blockDepth); w32(peak); w32(count);
        std::vector<StateK3> rows;
        rows.reserve(count);
        for (const auto& s : table) if (s.score) rows.push_back(s);
        std::sort(rows.begin(), rows.end(), [](const StateK3& a, const StateK3& b) {
            return std::tie(a.recent, a.blocked) < std::tie(b.recent, b.blocked);
        });
        for (const auto& s : rows) { w64(s.recent); w64(s.blocked); w32(s.score & SCORE_MASK); }
    }

    Result run(const std::string& certPath = "") {
        auto t0 = std::chrono::steady_clock::now();
        Result r;
        try {
            walk(1ULL, 0ULL, static_cast<u32>(q - p), firstDepth);
            while (!work.empty()) {
                u32 i = work.front(); work.pop_front();
                StateK3& s = table[i];
                s.score &= SCORE_MASK;
                walk(s.recent, s.blocked, s.score, blockDepth);
            }
        } catch (const std::length_error& e) {
            r.proved = false; r.reason = e.what();
            r.checkpoints = count; r.peak = peak; r.generated = generated;
            r.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return r;
        }
        verifying = true;
        walk(1ULL, 0ULL, static_cast<u32>(q - p), firstDepth);
        for (const auto& s : table) {
            if (s.score & QUEUED_BIT) throw std::logic_error("pending k3");
            if (s.score) walk(s.recent, s.blocked, s.score, blockDepth);
        }
        if (!certPath.empty()) writeCert(certPath);
        r.proved = true; r.reason = "OK";
        r.checkpoints = count; r.peak = peak; r.generated = generated;
        r.checked = checked; r.leaves = leaves;
        r.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return r;
    }
};

// ---------------- k = 4 (D <= 31) with BMI2 PEXT ASM ----------------
struct StateK4 { u64 recent; u32 blocked; u32 score; };

class EngineK4 {
    int D, p, q, firstDepth, blockDepth;
    u64 recentMask;
    u32 blockedMask;
    u32 scoreBudget;
    u64 visitBudget;
    std::vector<StateK4> table;
    std::deque<u32> work;
    bool verifying = false;
    u32 count = 0, peak = 0;
    u64 generated = 0, checked = 0, leaves = 0;

    u32 find(u64 recent, u32 blocked) const {
        u32 sm = static_cast<u32>(table.size() - 1);
        u32 i = static_cast<u32>(mix64(recent ^ (static_cast<u64>(blocked) * 0x9e3779b97f4a7c15ULL))) & sm;
        while (table[i].score && (table[i].recent != recent || table[i].blocked != blocked))
            i = (i + 1) & sm;
        return i;
    }

    void checkpoint(u64 recent, u32 blocked, u32 score) {
        u32 j = find(recent, blocked);
        StateK4& e = table[j];
        if (verifying) {
            ++leaves;
            if ((e.score & SCORE_MASK) < score) throw std::logic_error("uncovered checkpoint k=4");
            return;
        }
        if (!e.score) {
            if (count >= (table.size() / 8) * 7) throw std::length_error("checkpoint_table");
            ++count;
            e = {recent, blocked, 0};
        }
        if (score > (e.score & SCORE_MASK)) {
            if (!(e.score & QUEUED_BIT)) work.push_back(j);
            e.score = score | QUEUED_BIT;
        }
    }

    void walk(u64 recent, u32 blocked, u32 score, int depth) {
        if (verifying) {
            ++checked;
            if (score > peak) throw std::logic_error("intermediate score exceeds peak");
        } else {
            ++generated;
            if (generated > visitBudget) throw std::length_error("visit_budget");
            if (score > scoreBudget) throw std::length_error("score_budget");
            if (score > peak) peak = score;
        }
        if (depth == 0) { checkpoint(recent, blocked, score); return; }
        int maxGap = 1 + static_cast<int>(score - 1) / p;
        for (int g = 1; g <= maxGap; ++g) {
            if (g <= D && ((blocked >> (g - 1)) & 1U)) continue;
            u64 shifted = (g <= 2 * D && g < 64) ? (recent << g) : 0ULL;
            u32 ev = even_positions_asm(shifted);
            u32 fresh = static_cast<u32>(((shifted & static_cast<u64>(ev)) >> 1)) & blockedMask;
            u32 old = (g < D) ? (blocked >> g) : 0U;
            walk((1ULL | shifted) & recentMask, old | fresh,
                 score + static_cast<u32>(q) - static_cast<u32>(p * g), depth - 1);
        }
    }

public:
    EngineK4(int D_, int p_, int q_, int f_, int b_, int bits_, u32 sbud, u64 vbud)
        : D(D_), p(p_), q(q_), firstDepth(f_), blockDepth(b_),
          recentMask(mask64(2 * D_)), blockedMask(static_cast<u32>(mask64(D_))),
          scoreBudget(sbud), visitBudget(vbud), table(u64{1} << bits_) {}

    void writeCert(const std::string& path) const {
        std::ofstream out(path, std::ios::binary | std::ios::trunc);
        out.write("AP4BLK64", 8);
        auto w32 = [&](u32 v) { out.write(reinterpret_cast<const char*>(&v), 4); };
        auto w64 = [&](u64 v) { out.write(reinterpret_cast<const char*>(&v), 8); };
        w32(D); w32(p); w32(q); w32(firstDepth); w32(blockDepth); w32(peak); w32(count);
        std::vector<StateK4> rows;
        rows.reserve(count);
        for (const auto& s : table) if (s.score) rows.push_back(s);
        std::sort(rows.begin(), rows.end(), [](const StateK4& a, const StateK4& b) {
            return std::tie(a.recent, a.blocked) < std::tie(b.recent, b.blocked);
        });
        for (const auto& s : rows) { w64(s.recent); w32(s.blocked); w32(s.score & SCORE_MASK); }
    }

    Result run(const std::string& certPath = "") {
        auto t0 = std::chrono::steady_clock::now();
        Result r;
        try {
            walk(1ULL, 0U, static_cast<u32>(q - p), firstDepth);
            while (!work.empty()) {
                u32 i = work.front(); work.pop_front();
                StateK4& s = table[i];
                s.score &= SCORE_MASK;
                walk(s.recent, s.blocked, s.score, blockDepth);
            }
        } catch (const std::length_error& e) {
            r.proved = false; r.reason = e.what();
            r.checkpoints = count; r.peak = peak; r.generated = generated;
            r.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return r;
        }
        verifying = true;
        walk(1ULL, 0U, static_cast<u32>(q - p), firstDepth);
        for (const auto& s : table) {
            if (s.score & QUEUED_BIT) throw std::logic_error("pending k4");
            if (s.score) walk(s.recent, s.blocked, s.score, blockDepth);
        }
        if (!certPath.empty()) writeCert(certPath);
        r.proved = true; r.reason = "OK";
        r.checkpoints = count; r.peak = peak; r.generated = generated;
        r.checked = checked; r.leaves = leaves;
        r.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return r;
    }
};

// ---------------- k = 5 (D <= 32) and k = 6 (D <= 25) ----------------
struct StateK56 { u128 recent; u32 blocked; u32 score; };

template <int K>
class EngineK56 {
    static_assert(K == 5 || K == 6);
    int D, p, q, firstDepth, blockDepth;
    u128 recentMask;
    u32 blockedMask;
    u32 scoreBudget;
    u64 visitBudget;
    std::vector<StateK56> table;
    std::deque<u32> work;
    bool verifying = false;
    u32 count = 0, peak = 0;
    u64 generated = 0, checked = 0, leaves = 0;

    u32 find(u128 recent, u32 blocked) const {
        u32 sm = static_cast<u32>(table.size() - 1);
        u32 i = static_cast<u32>(mix128_32(recent, blocked)) & sm;
        while (table[i].score && (table[i].recent != recent || table[i].blocked != blocked))
            i = (i + 1) & sm;
        return i;
    }

    void checkpoint(u128 recent, u32 blocked, u32 score) {
        u32 j = find(recent, blocked);
        StateK56& e = table[j];
        if (verifying) {
            ++leaves;
            if ((e.score & SCORE_MASK) < score) throw std::logic_error("uncovered checkpoint k56");
            return;
        }
        if (!e.score) {
            if (count >= (table.size() / 8) * 7) throw std::length_error("checkpoint_table");
            ++count;
            e = {recent, blocked, 0};
        }
        if (score > (e.score & SCORE_MASK)) {
            if (!(e.score & QUEUED_BIT)) work.push_back(j);
            e.score = score | QUEUED_BIT;
        }
    }

    void walk(u128 recent, u32 blocked, u32 score, int depth) {
        if (verifying) {
            ++checked;
            if (score > peak) throw std::logic_error("intermediate score exceeds peak");
        } else {
            ++generated;
            if (generated > visitBudget) throw std::length_error("visit_budget");
            if (score > scoreBudget) throw std::length_error("score_budget");
            if (score > peak) peak = score;
        }
        if (depth == 0) { checkpoint(recent, blocked, score); return; }
        int maxGap = 1 + static_cast<int>(score - 1) / p;
        for (int g = 1; g <= maxGap; ++g) {
            if (g <= D && ((blocked >> (g - 1)) & 1U)) continue;
            u128 shifted = (g < (K - 2) * D + D && g < 128) ? (recent << g) : u128{0};
            // Wait: we need shifted bit up to (K-2)*D to test ages e, 2e, ..., (K-2)*e for e <= D!
            // Note: max bit needed in shifted is (K-2)*D:
            //   K=5: 3*D <= 96 < 128 (holds for D <= 42; we cap D <= 32 so blockedMask fits in u32)
            //   K=6: 4*D <= 100 < 128 (holds for D <= 31)
            u32 fresh = 0;
            u64 cand = static_cast<u64>(shifted >> 1) & static_cast<u64>(blockedMask);
            while (cand) {
                int e = tzcnt64_asm(cand) + 1;
                cand &= cand - 1;
                if constexpr (K == 5) {
                    if (((shifted >> (2 * e)) & 1) && ((shifted >> (3 * e)) & 1))
                        fresh |= (1U << (e - 1));
                } else {
                    if (((shifted >> (2 * e)) & 1) && ((shifted >> (3 * e)) & 1) && ((shifted >> (4 * e)) & 1))
                        fresh |= (1U << (e - 1));
                }
            }
            u32 old = (g < D) ? (blocked >> g) : 0U;
            // Store (K-2)*D bits of recent (ages 0 .. (K-2)*D - 1): wait!
            // At the NEXT jump g' >= 1, shifted = recent << g' puts old age (a) at new age (a + g').
            // Since we need new age up to (K-2)*D with g' >= 1, old age a can be at most (K-2)*D - 1!
            // So storing exactly (K-2)*D bits (bits 0 .. (K-2)*D - 1) is EXACT!
            walk((u128{1} | shifted) & recentMask, old | fresh,
                 score + static_cast<u32>(q) - static_cast<u32>(p * g), depth - 1);
        }
    }

public:
    EngineK56(int D_, int p_, int q_, int f_, int b_, int bits_, u32 sbud, u64 vbud)
        : D(D_), p(p_), q(q_), firstDepth(f_), blockDepth(b_),
          recentMask(mask128((K - 2) * D_)), blockedMask(static_cast<u32>(mask64(D_))),
          scoreBudget(sbud), visitBudget(vbud), table(u64{1} << bits_) {}

    void writeCert(const std::string& path) const {
        std::ofstream out(path, std::ios::binary | std::ios::trunc);
        out.write(K == 5 ? "AP5BLK64" : "AP6BLK64", 8);
        auto w32 = [&](u32 v) { out.write(reinterpret_cast<const char*>(&v), 4); };
        auto w64 = [&](u64 v) { out.write(reinterpret_cast<const char*>(&v), 8); };
        w32(D); w32(p); w32(q); w32(firstDepth); w32(blockDepth); w32(peak); w32(count);
        std::vector<StateK56> rows;
        rows.reserve(count);
        for (const auto& s : table) if (s.score) rows.push_back(s);
        std::sort(rows.begin(), rows.end(), [](const StateK56& a, const StateK56& b) {
            return std::tie(a.recent, a.blocked) < std::tie(b.recent, b.blocked);
        });
        for (const auto& s : rows) {
            w64(static_cast<u64>(s.recent));
            w64(static_cast<u64>(s.recent >> 64));
            w32(s.blocked);
            w32(s.score & SCORE_MASK);
        }
    }

    Result run(const std::string& certPath = "") {
        auto t0 = std::chrono::steady_clock::now();
        Result r;
        try {
            walk(u128{1}, 0U, static_cast<u32>(q - p), firstDepth);
            while (!work.empty()) {
                u32 i = work.front(); work.pop_front();
                StateK56& s = table[i];
                s.score &= SCORE_MASK;
                walk(s.recent, s.blocked, s.score, blockDepth);
            }
        } catch (const std::length_error& e) {
            r.proved = false; r.reason = e.what();
            r.checkpoints = count; r.peak = peak; r.generated = generated;
            r.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return r;
        }
        verifying = true;
        walk(u128{1}, 0U, static_cast<u32>(q - p), firstDepth);
        for (const auto& s : table) {
            if (s.score & QUEUED_BIT) throw std::logic_error("pending k56");
            if (s.score) walk(s.recent, s.blocked, s.score, blockDepth);
        }
        if (!certPath.empty()) writeCert(certPath);
        r.proved = true; r.reason = "OK";
        r.checkpoints = count; r.peak = peak; r.generated = generated;
        r.checked = checked; r.leaves = leaves;
        r.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return r;
    }
};

static void self_test() {
    // 1. Verify hardware BMI2 PEXT ASM vs portable reference on 50,000 pseudorandom 64-bit words
    u64 x = 0x123456789abcdef0ULL;
    for (int i = 0; i < 50000; ++i) {
        x = mix64(x + static_cast<u64>(i));
        if (even_positions_asm(x) != even_positions_portable(x))
            throw std::runtime_error("BMI2 pext ASM mismatch!");
    }
    // 2. Cross-check known exact peak surpluses against repository records across k=3,4,5,6
    auto r3_12 = EngineK3(12, 56, 177, 1, 1, 18, 50000, 50000000).run();
    if (!r3_12.proved || r3_12.peak != 632) throw std::runtime_error("k3 D12 peak mismatch");
    auto r3_27 = EngineK3(27, 2, 7, 1, 1, 18, 50000, 50000000).run();
    if (!r3_27.proved || r3_27.peak != 30) throw std::runtime_error("k3 D27 peak mismatch");
    auto r3_28 = EngineK3(28, 8, 29, 1, 1, 20, 50000, 50000000).run();
    if (!r3_28.proved || r3_28.peak != 136) throw std::runtime_error("k3 D28 peak mismatch");
    auto r4_11 = EngineK4(11, 27, 56, 1, 1, 18, 50000, 50000000).run();
    if (!r4_11.proved || r4_11.peak != 215) throw std::runtime_error("k4 D11 peak mismatch");
    auto r4_17 = EngineK4(17, 5, 11, 1, 1, 20, 50000, 50000000).run();
    if (!r4_17.proved || r4_17.peak != 50) throw std::runtime_error("k4 D17 peak mismatch");
    auto r5_7 = EngineK56<5>(7, 16, 25, 1, 1, 18, 50000, 50000000).run();
    if (!r5_7.proved || r5_7.peak != 96) throw std::runtime_error("k5 D7 peak mismatch");
    auto r6_5 = EngineK56<6>(5, 11, 15, 1, 1, 16, 50000, 50000000).run();
    if (!r6_5.proved || r6_5.peak != 44) throw std::runtime_error("k6 D5 peak mismatch");
    auto r6_6 = EngineK56<6>(6, 5, 7, 1, 1, 16, 50000, 50000000).run();
    if (!r6_6.proved || r6_6.peak != 24) throw std::runtime_error("k6 D6 peak mismatch");
    // Also verify block-checkpointing preserves exact peak on k=3 D=27 and k=4 D=17
    auto r3_27_blk = EngineK3(27, 2, 7, 10, 4, 18, 50000, 50000000).run();
    if (!r3_27_blk.proved || r3_27_blk.peak != 30) throw std::runtime_error("k3 D27 block mismatch");
    auto r4_17_blk = EngineK4(17, 5, 11, 12, 4, 18, 50000, 50000000).run();
    if (!r4_17_blk.proved || r4_17_blk.peak != 50) throw std::runtime_error("k4 D17 block mismatch");
    std::printf("SELF_TEST PASS: BMI2 PEXT ASM (50,000 words) + 10 exact k=3,4,5,6 benchmarks bit-exact!\n");
    std::printf("  k3 D12 (56/177): ckpt=%u peak=%u (%.3fs)\n", r3_12.checkpoints, r3_12.peak, r3_12.secs);
    std::printf("  k3 D27 (2/7):    ckpt=%u->%u (block!) peak=%u\n", r3_27.checkpoints, r3_27_blk.checkpoints, r3_27_blk.peak);
    std::printf("  k4 D17 (5/11):   ckpt=%u->%u (block!) peak=%u\n", r4_17.checkpoints, r4_17_blk.checkpoints, r4_17_blk.peak);
    std::printf("  k5 D7  (16/25):  ckpt=%u peak=%u\n", r5_7.checkpoints, r5_7.peak);
    std::printf("  k6 D5  (11/15):  ckpt=%u peak=%u\n", r6_5.checkpoints, r6_5.peak);
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        self_test();
        return 0;
    }
    if (argc < 8) {
        std::fprintf(stderr, "Usage:\n  %s --self-test\n  %s k D p q firstDepth blockDepth bits [scoreBudget] [visitBudget] [certPath]\n", argv[0], argv[0]);
        return 2;
    }
    int k = std::stoi(argv[1]);
    int D = std::stoi(argv[2]);
    int p = std::stoi(argv[3]);
    int q = std::stoi(argv[4]);
    int first = std::stoi(argv[5]);
    int block = std::stoi(argv[6]);
    int bits = std::stoi(argv[7]);
    u32 sbud = (argc >= 9) ? static_cast<u32>(std::stoul(argv[8])) : 200000U;
    u64 vbud = (argc >= 10) ? static_cast<u64>(std::stoull(argv[9])) : 2000000000ULL;
    std::string cert = (argc >= 11) ? std::string(argv[10]) : "";

    Result r;
    if (k == 3) {
        if (D > 63) throw std::invalid_argument("k=3 supports D <= 63");
        r = EngineK3(D, p, q, first, block, bits, sbud, vbud).run(cert);
    } else if (k == 4) {
        if (D > 31) throw std::invalid_argument("k=4 supports D <= 31");
        r = EngineK4(D, p, q, first, block, bits, sbud, vbud).run(cert);
    } else if (k == 5) {
        if (D > 32) throw std::invalid_argument("k=5 supports D <= 32");
        r = EngineK56<5>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    } else if (k == 6) {
        if (D > 25) throw std::invalid_argument("k=6 supports D <= 25");
        r = EngineK56<6>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    } else {
        throw std::invalid_argument("k must be 3, 4, 5, or 6");
    }

    if (r.proved) {
        std::printf("PROVED k=%d D=%d frac=%d/%d first=%d block=%d ckpt=%u peak=%u gen=%llu chk=%llu leaves=%llu secs=%.3f\n",
                    k, D, p, q, first, block, r.checkpoints, r.peak,
                    static_cast<unsigned long long>(r.generated),
                    static_cast<unsigned long long>(r.checked),
                    static_cast<unsigned long long>(r.leaves), r.secs);
        return 0;
    } else {
        std::printf("LIMIT k=%d D=%d frac=%d/%d reason=%s ckpt=%u peak=%u gen=%llu secs=%.3f\n",
                    k, D, p, q, r.reason.c_str(), r.checkpoints, r.peak,
                    static_cast<unsigned long long>(r.generated), r.secs);
        return 1;
    }
}
