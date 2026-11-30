// STRIKE 2: Beyond D = 51! Cyclic lower-witness search + Flat Open-Addressed 128-bit positive-prefix solver for beta_3(52)!
// Memory-compact flat hash table (24 bytes/slot vs std::unordered_map's 64 bytes/slot -> 2.7x lower RAM!)
// Compile: g++ -O3 -std=c++20 -march=native cyclic_and_prefix_d52.cpp -o cyclic_and_prefix_d52.exe
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

inline u128 bit128(int i) { return u128{1} << i; }
inline int ctz128(u128 m) {
    u64 lo = static_cast<u64>(m);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<u64>(m >> 64));
}

// 1. Ballot-prefix cyclic search for k = 3 at cutoff D = 52 across periods P = 53..95
class CyclicSearch3 {
    static constexpr int CHUNK = 6;
    using Chunk = std::array<u128, 1 << CHUNK>;
    int n, cutoff, goal, chunks;
    std::vector<std::vector<Chunk>> completions;
    std::vector<u128> conflicts, deadline;
    u128 all, witness = 0;
    bool possible = true;
    u64 nodes = 0, node_cap;

    bool dfs(u128 selected, int size, u128 available) {
        if (++nodes > node_cap) return false;
        if (size == goal) { witness = selected; return true; }
        u128 next = available & deadline[size];
        while (next) {
            int x = ctz128(next);
            next &= next - 1;
            available &= available - 1;
            u128 forbidden = conflicts[x];
            u128 s = selected;
            for (int i = 0; s; ++i, s >>= CHUNK)
                forbidden |= completions[x][i][static_cast<unsigned>(s) & 63u];
            if (dfs(selected | bit128(x), size + 1, available & ~forbidden)) return true;
        }
        return false;
    }

public:
    CyclicSearch3(int p, int dmax, int m, u64 cap = 8000000)
        : n(p), cutoff(dmax), goal(m), chunks((p + 5) / 6),
          completions(n, std::vector<Chunk>(chunks)), conflicts(n, 0),
          deadline(goal, 0), all(bit128(n) - 1), node_cap(cap) {
        for (int size = 0; size < goal; ++size)
            deadline[size] = bit128(size * n / goal + 1) - 1;
        std::vector<std::vector<u128>> pair(n, std::vector<u128>(n, 0));
        for (int i = 0; i < n; ++i)
            for (int d = 1; d <= cutoff; ++d) {
                int j = (i + d) % n, k = (j + d) % n;
                if (i == j) { possible = false; continue; }
                if (i == k) { conflicts[i] |= bit128(j); conflicts[j] |= bit128(i); continue; }
                int e[3] = {i, j, k};
                for (int a : e) for (int b : e) if (a != b)
                    pair[a][b] |= bit128(i + j + k - a - b);
            }
        for (int x = 0; x < n; ++x)
            for (int i = 0; i < chunks; ++i)
                for (unsigned msk = 1; msk < 64; ++msk) {
                    int y = 6 * i + std::countr_zero(msk);
                    completions[x][i][msk] = completions[x][i][msk & (msk - 1)] | (y < n ? pair[x][y] : u128{0});
                }
    }
    bool run() { return possible && dfs(0, 0, all); }
    bool timed_out() const { return nodes > node_cap; }
    u128 get_witness() const { return witness; }
    u64 visits() const { return nodes; }
    int first_ap_step() const {
        for (int d = 1; d <= n; ++d)
            for (int i = 0; i < n; ++i)
                if (((witness >> i) & 1) && ((witness >> ((i + d) % n)) & 1) && ((witness >> ((i + 2 * d) % n)) & 1))
                    return d;
        return n;
    }
};

// 2. Flat Open-Addressed 128-bit positive-prefix solver (24 bytes/slot, zero heap nodes!)
struct FlatSlot {
    u64 lo, hi;
    int best;
    uint8_t state; // 0 = empty, 1 = occupied not pending, 2 = occupied & pending
};
static_assert(sizeof(FlatSlot) == 24, "Compact 24-byte slot");

inline u64 hash128(u128 w) noexcept {
    u64 lo = static_cast<u64>(w);
    u64 hi = static_cast<u64>(w >> 64);
    u64 h = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27; h *= 0x94d049bb133111ebULL;
    return h ^ (h >> 31);
}

inline bool permits3(int d, u128 prev, int gap) noexcept {
    if (gap > d) return true;
    int max_a = d - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int age = std::countr_zero(cand);
        if ((prev >> (2 * age + gap)) & 1) return false;
        cand &= cand - 1;
    }
    return true;
}

void solve_flat_upper3(int D, int p, int q, std::size_t cap_pow2 = (1ULL << 24), u64 visit_cap = 45000000) {
    // cap_pow2 = 16,777,216 slots -> 402 MB flat vector, supports up to 11.7M states (load <= 0.70)!
    std::vector<FlatSlot> table(cap_pow2, FlatSlot{0, 0, 0, 0});
    const std::size_t mask = cap_pow2 - 1;
    const std::size_t max_states = (cap_pow2 * 7) / 10;
    const u128 history_mask = (2 * D >= 128) ? ~u128{0} : (bit128(2 * D) - 1);

    auto find_or_insert = [&](u128 key, int sc, bool& updated) -> std::size_t {
        u64 lo = static_cast<u64>(key), hi = static_cast<u64>(key >> 64);
        std::size_t idx = static_cast<std::size_t>(hash128(key)) & mask;
        while (true) {
            if (table[idx].state == 0) {
                table[idx] = FlatSlot{lo, hi, sc, 2};
                updated = true;
                return idx;
            }
            if (table[idx].lo == lo && table[idx].hi == hi) {
                if (sc > table[idx].best) {
                    table[idx].best = sc;
                    updated = true;
                } else {
                    updated = false;
                }
                return idx;
            }
            idx = (idx + 1) & mask;
        }
    };

    auto lookup = [&](u128 key) -> int {
        u64 lo = static_cast<u64>(key), hi = static_cast<u64>(key >> 64);
        std::size_t idx = static_cast<std::size_t>(hash128(key)) & mask;
        while (table[idx].state != 0) {
            if (table[idx].lo == lo && table[idx].hi == hi) return table[idx].best;
            idx = (idx + 1) & mask;
        }
        return -1;
    };

    std::deque<uint32_t> pending;
    bool upd = false;
    std::size_t init_idx = find_or_insert(u128{1}, q - p, upd);
    pending.push_back(static_cast<uint32_t>(init_idx));
    std::size_t n_states = 1;
    int max_surplus = q - p;
    u64 visits = 0, verified_edges = 0;
    bool limited = false;

    while (!pending.empty() && !limited) {
        uint32_t cur_idx = pending.front();
        pending.pop_front();
        table[cur_idx].state = 1;
        u128 st = (u128{table[cur_idx].hi} << 64) | table[cur_idx].lo;
        int surplus = table[cur_idx].best;
        ++visits;

        int max_gap = 1 + (surplus - 1) / p;
        for (int gap = 1; gap <= max_gap; ++gap) {
            if (!permits3(D, st, gap)) continue;
            u128 next = (gap >= 2 * D) ? u128{1} : (((st << gap) | u128{1}) & history_mask);
            int sc = surplus + q - p * gap;
            bool was_empty = false;
            u64 lo = static_cast<u64>(next), hi = static_cast<u64>(next >> 64);
            std::size_t idx = static_cast<std::size_t>(hash128(next)) & mask;
            while (table[idx].state != 0 && !(table[idx].lo == lo && table[idx].hi == hi))
                idx = (idx + 1) & mask;
            if (table[idx].state == 0) {
                table[idx] = FlatSlot{lo, hi, sc, 2};
                ++n_states;
                if (sc > max_surplus) max_surplus = sc;
                pending.push_back(static_cast<uint32_t>(idx));
            } else if (sc > table[idx].best) {
                table[idx].best = sc;
                if (sc > max_surplus) max_surplus = sc;
                if (table[idx].state != 2) {
                    table[idx].state = 2;
                    pending.push_back(static_cast<uint32_t>(idx));
                }
            }
        }
        if (n_states >= max_states || visits >= visit_cap || max_surplus >= 8000)
            limited = true;
    }

    if (!limited) {
        if (lookup(u128{1}) < q - p) throw std::runtime_error("init fail");
        for (const auto& slot : table) {
            if (slot.state == 0) continue;
            if (slot.state == 2) throw std::runtime_error("unfinished");
            u128 st = (u128{slot.hi} << 64) | slot.lo;
            int max_gap = 1 + (slot.best - 1) / p;
            for (int gap = 1; gap <= max_gap; ++gap) {
                if (!permits3(D, st, gap)) continue;
                u128 next = (gap >= 2 * D) ? u128{1} : (((st << gap) | u128{1}) & history_mask);
                int sc = slot.best + q - p * gap;
                if (lookup(next) < sc) throw std::runtime_error("potential fail");
                ++verified_edges;
            }
        }
    }
    std::cout << "FLAT_UPPER D=" << D << " " << p << "/" << q << " (" << (double(p)/q) << ")"
              << " | " << (limited ? "LIMIT" : "UPPER_PROVED!")
              << " | states=" << n_states << " visits=" << visits
              << " max_surplus=" << max_surplus << " verified_edges=" << verified_edges << std::endl;
}

std::string mask_to_str(u128 m, int P) {
    std::string s(P, '0');
    for (int i = 0; i < P; ++i) if ((m >> i) & 1) s[i] = '1';
    return s;
}

int main() {
    // 0. Quick cross-check flat solver on Astra's exact D=39 <= 3/13? Use D=28 <= 8/29 & D=37 <= 10/39 first!
    solve_flat_upper3(28, 8, 29, 1ULL << 20);
    solve_flat_upper3(37, 10, 39, 1ULL << 20);

    // 1. Cyclic lower-witness sweep for D = 52 across periods P = 53..95
    std::cout << "\n=== CYCLIC LOWER-WITNESS SWEEP FOR beta_3(52) (P = 53..95) ===\n";
    int best_p = 11, best_q = 53; // known cap_3(Z_53) = 11 -> 0.2075
    for (int P = 53; P <= 95; ++P) {
        int lo_m = (best_p * P) / best_q + 1;
        int hi_m = (3 * P) / 13; // cannot exceed beta_3(51) = 3/13
        for (int m = hi_m; m >= lo_m; --m) {
            if (m * best_q <= best_p * P) break;
            CyclicSearch3 cs(P, 52, m, 3000000);
            if (cs.run()) {
                int g = std::gcd(m, P);
                best_p = m / g; best_q = P / g;
                std::cout << "  NEW BEST D=52 LOWER: P=" << P << " ones=" << m
                          << " density=" << best_p << "/" << best_q << " (" << (double(best_p)/best_q) << ")"
                          << " first_ap=" << cs.first_ap_step()
                          << " word=" << mask_to_str(cs.get_witness(), P) << std::endl;
                break;
            }
        }
    }

    // 2. Test strict drop below 3/13 = 0.230769 at D = 52 using flat 24-byte/slot table!
    std::cout << "\n=== FLAT-HASH UPPER BOUND SWEEP FOR beta_3(52) (< 3/13 = 0.230769) ===\n";
    // Test 11/48 (0.22917), 9/40 (0.22500), 2/9 (0.22222)
    solve_flat_upper3(52, 11, 48, 1ULL << 25, 60000000); // 33.5M slots = 805 MB -> supports 23.5M states!
    solve_flat_upper3(52, 9, 40, 1ULL << 25, 60000000);
    solve_flat_upper3(52, 2, 9, 1ULL << 25, 60000000);
    return 0;
}
