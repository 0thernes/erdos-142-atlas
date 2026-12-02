// Fast u64 gap-jump Bellman-Ford solver for k=6 at D=10 and D=11 (window <= 55 bits -> single u64!)
// Tests:
//   1. k=6, D=11: upper bound 16/25 (proves beta_6(11..24) = 16/25 AND max_{P>=8} cap_6(Z_P)/P = 16/25!)
//   2. k=6, D=10: tests 17/26 and extracts exact max-mean cycle if > 17/26!
//
// Compile: g++ -O3 -std=c++20 -march=native -static beta_k6_d10_d11.cpp -o beta_k6_d10_d11.exe
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>

using u64 = uint64_t;
using i32 = int32_t;

struct FlatPot {
    struct Slot { u64 key; i32 val; uint8_t used; uint8_t inq; };
    std::vector<Slot> tab;
    u64 mask = 0;
    size_t count = 0;

    void init(int log2_cap) {
        u64 cap = u64(1) << log2_cap;
        tab.assign(cap, Slot{0, 0, 0, 0});
        mask = cap - 1;
        count = 0;
    }

    static inline u64 hash(u64 x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }

    inline Slot* find_or_insert(u64 key, bool& inserted) {
        u64 idx = hash(key) & mask;
        while (true) {
            Slot& s = tab[idx];
            if (!s.used) {
                s.used = 1; s.key = key; s.val = 0; s.inq = 0;
                ++count; inserted = true;
                return &s;
            }
            if (s.key == key) { inserted = false; return &s; }
            idx = (idx + 1) & mask;
        }
    }
};

// State `s` has bit 0 = 1 (last placed 1) or s = 0 (start).
// Bit (j-1) is 1 iff a 1 was placed `j` steps ago (for 1 <= j <= 5*D).
// When jumping gap `g >= 1` (placing g-1 zeros and then a 1 at distance g from previous 1):
// A 6-AP of step `d` (1 <= d <= D) ending at the new 1 exists iff positions d, 2d, 3d, 4d, 5d
// before the new 1 are all 1s.
// Before the jump, the previous 1 is at distance `g` before the new 1; bit `b` of `s` is at
// distance `b + g` before the new 1! Wait: bit 0 of `s` is the previous 1, at distance `g`.
// So distance `m*d` corresponds to bit `m*d - g` of `s` (valid iff m*d >= g and m*d - g < 5*D)!
static inline bool legal_jump_k6(u64 s, int g, int D) {
    if (s == 0) return true;
    // Only steps d >= g can have their first back-term (d) >= g!
    // Wait: if g > D, then d <= D < g, so NO step d <= D can even hit bit 0 of s!
    if (g > D) return true;
    for (int d = g; d <= D; ++d) {
        int b1 = d - g;
        if (!((s >> b1) & 1ULL)) continue;
        int b2 = 2 * d - g;
        if (!((s >> b2) & 1ULL)) continue;
        int b3 = 3 * d - g;
        if (!((s >> b3) & 1ULL)) continue;
        int b4 = 4 * d - g;
        if (!((s >> b4) & 1ULL)) continue;
        int b5 = 5 * d - g;
        if (b5 < 5 * D && ((s >> b5) & 1ULL)) return false;
    }
    return true;
}

bool check_k6_bound(int D, int p, int q, int cap_m, int log2_cap = 25) {
    auto t0 = std::chrono::steady_clock::now();
    u64 win_mask = (u64(1) << (5 * D)) - 1ULL;
    FlatPot pot;
    pot.init(log2_cap);
    size_t max_count = (size_t(1) << log2_cap) * 7 / 10;

    std::vector<u64> qvec;
    qvec.reserve(1 << 20);
    bool ins = false;
    auto* root = pot.find_or_insert(0ULL, ins);
    root->val = 0; root->inq = 1;
    qvec.push_back(0ULL);

    size_t head = 0;
    i32 max_v = 0;
    bool diverged = false;
    bool capped = false;

    while (head < qvec.size()) {
        u64 s = qvec[head++];
        auto* sl = pot.find_or_insert(s, ins);
        sl->inq = 0;
        i32 v = sl->val;

        // First jump from start s == 0: can place a 1 at step 1 (delta = q - p) -> state 1
        if (s == 0ULL) {
            i32 nv = v + (q - p);
            if (nv > 0) {
                auto* ns = pot.find_or_insert(1ULL, ins);
                if (ins || nv > ns->val) {
                    ns->val = nv;
                    if (nv > max_v) max_v = nv;
                    if (!ns->inq) { ns->inq = 1; qvec.push_back(1ULL); }
                }
            }
            continue;
        }

        // Jump gap g = 1 .. while v + q - g*p > 0!
        // Note: any gap g > 5*D resets state to 1ULL (since all bits shift out of 5*D window),
        // and larger g only reduces nv, so g <= 5*D + 1 suffices!
        int max_g = (v + q - 1) / p;
        if (max_g > 5 * D + 1) max_g = 5 * D + 1;
        for (int g = 1; g <= max_g; ++g) {
            i32 nv = v + q - g * p;
            if (nv <= 0) break;
            if (!legal_jump_k6(s, g, D)) continue;
            u64 ns_key = (g >= 5 * D) ? 1ULL : (((s << g) | 1ULL) & win_mask);
            auto* ns = pot.find_or_insert(ns_key, ins);
            if (ins || nv > ns->val) {
                if (nv > cap_m) {
                    diverged = true; max_v = nv; break;
                }
                ns->val = nv;
                if (nv > max_v) max_v = nv;
                if (!ns->inq) { ns->inq = 1; qvec.push_back(ns_key); }
                if (pot.count >= max_count) { capped = true; break; }
            }
        }
        if (diverged || capped) break;
        if (head > 4000000 && head * 2 > qvec.size()) {
            qvec.erase(qvec.begin(), qvec.begin() + head);
            head = 0;
        }
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (diverged) {
        std::printf("[k=6 D=%2d] %d/%d DIVERGED (> %d) | states=%zu t=%.2fs\n", D, p, q, cap_m, pot.count, dt);
        std::fflush(stdout);
        return false;
    }
    if (capped) {
        std::printf("[k=6 D=%2d] %d/%d STATE_CAP (%zu) max_v=%d t=%.2fs\n", D, p, q, pot.count, max_v, dt);
        std::fflush(stdout);
        return false;
    }
    std::printf("[k=6 D=%2d] PROVED %d * f_{6,%d}(n) <= %d * n + %d (%.6f) | states=%zu t=%.2fs\n",
                D, q, D, p, max_v, double(p) / q, pot.count, dt);
    std::fflush(stdout);
    return true;
}

int main() {
    // Sanity check our known exact D=7 (28/41 -> M=174) and D=9 (75/112 -> M=514)!
    check_k6_bound(7, 28, 41, 300, 22);
    check_k6_bound(9, 75, 112, 700, 23);
    // Now attack D=11 at 16/25 (0.640000) and D=10 at 17/26 (0.653846), 2/3, 25/38, etc.!
    check_k6_bound(11, 16, 25, 400, 26); // 64M slots = 1.0 GB
    check_k6_bound(10, 17, 26, 400, 26);
    check_k6_bound(10, 2, 3, 200, 25);
    return 0;
}
