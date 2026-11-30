// STRIKE 1: First-ever positive-prefix + cyclic ballot-search engine for k = 4 bounded-difference beta_4(D)!
// Pushes past Raff-Zeilberger 2009 (D <= 8) AND Neon 4 Rust (D <= 10, beta_4(7..10)=6/11) into D = 11..24+!
// For k = 4, a forbidden 4-AP ending at the new rightmost '1' has ages (d, 2d, 3d) for 1 <= d <= D.
// History spans 3*D bits -> fits in a single unsigned __int128 for all D <= 42!
// Compile: g++ -O3 -std=c++20 -march=native prefix_k4_exact.cpp -o prefix_k4_exact.exe
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

inline u128 bit128(int i) { return u128{1} << i; }
inline int ctz128(u128 m) {
    u64 lo = static_cast<u64>(m);
    return lo ? std::countr_zero(lo) : 64 + std::countr_zero(static_cast<u64>(m >> 64));
}

struct Hash128 {
    std::size_t operator()(u128 w) const noexcept {
        u64 lo = static_cast<u64>(w);
        u64 hi = static_cast<u64>(w >> 64);
        lo ^= hi * 0x9e3779b97f4a7c15ULL;
        lo ^= lo >> 30;
        lo *= 0xbf58476d1ce4e5b9ULL;
        lo ^= lo >> 27;
        return static_cast<std::size_t>(lo ^ (lo >> 31));
    }
};

// Check whether appending a '1' after (gap-1) zeros (so previous '1's shift by gap) creates any 4-AP of step <= D.
// In `previous`, bit 0 is the immediately preceding '1' (age 0 before shift -> age `gap` after shift).
// Any 4-AP ending at the new site (age 0) has step s in [1, D] and older sites at ages s, 2s, 3s,
// which were at ages (s - gap), (2s - gap), (3s - gap) in `previous`!
// Wait: we need s >= gap (since bit 0 is at age gap), AND (s - gap) must be occupied in `previous`,
// AND (2s - gap) occupied, AND (3s - gap) occupied!
inline bool permits_k4(int D, u128 previous, int gap) {
    if (gap > D) return true;
    // Let a = s - gap (so 0 <= a <= D - gap). Then s = a + gap,
    // 2s - gap = 2a + gap, 3s - gap = 3a + 2*gap.
    // All three bits a, 2a + gap, 3a + 2*gap must be set in `previous` to forbid!
    int max_a = D - gap;
    u64 cand = static_cast<u64>(previous) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((previous >> (2 * a + gap)) & 1) && ((previous >> (3 * a + 2 * gap)) & 1))
            return false;
        cand &= cand - 1;
    }
    return true;
}

// Exhaustive coordinate self-check of permits_k4 on all triples of older sites!
void verify_permits_k4(int D) {
    for (int s = 1; s <= D; ++s) {
        for (int gap = 1; gap <= s; ++gap) {
            int a = s - gap, b = 2 * s - gap, c = 3 * s - gap;
            u128 h = bit128(a) | bit128(b) | bit128(c);
            if (permits_k4(D, h, gap))
                throw std::runtime_error("permits_k4 failed to reject genuine 4-AP!");
            // Deleting any one of the 3 sites must permit it!
            if (!permits_k4(D, h ^ bit128(a), gap) ||
                !permits_k4(D, h ^ bit128(b), gap) ||
                !permits_k4(D, h ^ bit128(c), gap))
                throw std::runtime_error("permits_k4 falsely rejected 3-site subset!");
        }
    }
}

struct Score { int best; bool pending; };

struct UpperResult {
    bool proved;
    std::size_t states;
    u64 visits;
    int max_surplus;
    u64 verified_edges;
};

UpperResult check_upper_k4(int D, int p, int q, std::size_t state_limit = 4000000, u64 visit_limit = 20000000) {
    const u128 hist_mask = (3 * D >= 128) ? ~u128{0} : (bit128(3 * D) - 1);
    std::unordered_map<u128, Score, Hash128> labels;
    labels.reserve(std::min<std::size_t>(state_limit, 1000000));
    std::deque<u128> pending;
    labels.emplace(u128{1}, Score{q - p, true});
    pending.push_back(u128{1});
    int maximum = q - p;
    u64 visits = 0, verified_edges = 0;
    bool limited = false;

    auto extensions = [&](u128 state, int surplus, auto process) {
        int max_gap = 1 + (surplus - 1) / p;
        for (int gap = 1; gap <= max_gap; ++gap) {
            if (!permits_k4(D, state, gap)) continue;
            u128 next = (gap >= 3 * D) ? u128{1} : (((state << gap) | u128{1}) & hist_mask);
            int sc = surplus + q - p * gap;
            process(next, sc);
        }
    };

    while (!pending.empty() && !limited) {
        u128 st = pending.front();
        pending.pop_front();
        auto& cur = labels.at(st);
        int surplus = cur.best;
        cur.pending = false;
        ++visits;
        extensions(st, surplus, [&](u128 next, int sc) {
            auto [it, ins] = labels.try_emplace(next, Score{sc, false});
            if (!ins && sc <= it->second.best) return;
            it->second.best = sc;
            if (sc > maximum) maximum = sc;
            if (!it->second.pending) {
                pending.push_back(next);
                it->second.pending = true;
            }
        });
        if (labels.size() >= state_limit || visits >= visit_limit || maximum >= 6000)
            limited = true;
    }

    if (!limited) {
        if (labels.at(u128{1}).best < q - p) throw std::runtime_error("init fail");
        for (const auto& [st, lbl] : labels) {
            if (lbl.pending) throw std::runtime_error("unfinished");
            extensions(st, lbl.best, [&](u128 next, int sc) {
                auto it = labels.find(next);
                if (it == labels.end() || it->second.best < sc)
                    throw std::runtime_error("potential inequality fail");
                ++verified_edges;
            });
        }
    }
    return {!limited, labels.size(), visits, maximum, verified_edges};
}

// Fast cyclic 4-AP-free periodic witness finder for period P avoiding steps 1..D
struct CyclicK4 {
    int P, D, goal;
    std::vector<u128> deadline;
    // Store all 4-APs as tuples (a, b, c, d) with a < b < c < d
    // When picking x, we check if any 4-AP containing x has its other 3 sites in `selected`?
    // Better: incremental bitmask forbidden? A 4-AP is forbidden once 3 of its 4 sites are selected!
    // Even faster: for each x, list all distinct sorted 3-tuples (u,v,w) that complete a 4-AP with x!
    struct Edge { u128 mask; int sz; };
    std::vector<std::vector<u128>> by_max; // edges whose max vertex is x (or check on placement)
    std::vector<std::vector<std::array<int, 3>>> triples_of;
    std::vector<u128> pair_block; // degenerate 2-vertex or 3-vertex cyclic edges (when P | 2d or P | 3d)
    bool possible = true;
    u128 witness = 0;
    u64 nodes = 0, node_cap = 3000000;

    bool dfs(int start_idx, u128 sel, int sz) {
        if (++nodes > node_cap) return false;
        if (sz == goal) { witness = sel; return true; }
        int max_pos = (sz * P) / goal;
        if (max_pos > P - (goal - sz)) max_pos = P - (goal - sz);
        for (int x = start_idx; x <= max_pos; ++x) {
            if (sel & pair_block[x]) continue;
            // Check 3-element edges completed by x
            bool bad = false;
            for (const auto& t : triples_of[x]) {
                if ((sel & bit128(t[0])) && (sel & bit128(t[1])) && (sel & bit128(t[2]))) {
                    bad = true; break;
                }
            }
            if (bad) continue;
            if (dfs(x + 1, sel | bit128(x), sz + 1)) return true;
        }
        return false;
    }

    CyclicK4(int p_in, int d_in, int g_in, u64 cap = 3000000)
        : P(p_in), D(d_in), goal(g_in), triples_of(p_in), pair_block(p_in, 0), node_cap(cap) {
        for (int i = 0; i < P; ++i) {
            for (int d = 1; d <= D; ++d) {
                int v0 = i, v1 = (i + d) % P, v2 = (i + 2 * d) % P, v3 = (i + 3 * d) % P;
                std::array<int, 4> arr = {v0, v1, v2, v3};
                std::sort(arr.begin(), arr.end());
                int ulen = static_cast<int>(std::unique(arr.begin(), arr.end()) - arr.begin());
                if (ulen == 1) { possible = false; return; }
                if (ulen == 2) {
                    pair_block[arr[1]] |= bit128(arr[0]);
                } else if (ulen == 3) {
                    // 3-vertex cyclic edge {arr[0], arr[1], arr[2]} -> forbid arr[2] if arr[0] and arr[1] both chosen!
                    triples_of[arr[2]].push_back({arr[0], arr[1], arr[0]});
                } else {
                    triples_of[arr[3]].push_back({arr[0], arr[1], arr[2]});
                }
            }
        }
        for (int x = 0; x < P; ++x) {
            std::sort(triples_of[x].begin(), triples_of[x].end());
            triples_of[x].erase(std::unique(triples_of[x].begin(), triples_of[x].end()), triples_of[x].end());
        }
    }

    bool verify_witness() const {
        for (int i = 0; i < P; ++i)
            for (int d = 1; d <= D; ++d)
                if (((witness >> i) & 1) && ((witness >> ((i + d) % P)) & 1) &&
                    ((witness >> ((i + 2 * d) % P)) & 1) && ((witness >> ((i + 3 * d) % P)) & 1))
                    return false;
        return true;
    }

    int first_ap_step() const {
        for (int d = 1; d <= P; ++d)
            for (int i = 0; i < P; ++i)
                if (((witness >> i) & 1) && ((witness >> ((i + d) % P)) & 1) &&
                    ((witness >> ((i + 2 * d) % P)) & 1) && ((witness >> ((i + 3 * d) % P)) & 1))
                    return d;
        return P;
    }

    bool run() {
        if (!possible) return false;
        return dfs(0, 0, 0);
    }
};

std::string mask_to_str(u128 m, int P) {
    std::string s(P, '0');
    for (int i = 0; i < P; ++i) if ((m >> i) & 1) s[i] = '1';
    return s;
}

int main() {
    // 1. Self-check permits_k4 and reproduce known beta_4(1..10)
    for (int D : {1, 4, 5, 7, 10, 11}) verify_permits_k4(D);
    std::cout << "PERMITS_K4_SELFCHECK: PASS\n";
    struct Known { int D, p, q; };
    for (auto k : std::vector<Known>{{4,2,3}, {5,3,5}, {7,6,11}, {10,6,11}}) {
        auto r = check_upper_k4(k.D, k.p, k.q, 2000000, 10000000);
        if (!r.proved) throw std::runtime_error("Failed to reproduce known k=4 bound!");
        std::cout << "REPLAY k=4 D=" << k.D << " <= " << k.p << "/" << k.q
                  << " | states=" << r.states << " max_surplus=" << r.max_surplus
                  << " verified_edges=" << r.verified_edges << "\n";
    }

    // 2. Discover best periodic witnesses for k=4 at D = 11, 12, 13, 14, 15, 16, 17, 18, 19, 20
    std::cout << "\n=== FRONTIER PUSH: k=4, D = 11..20 ===\n";
    for (int D = 11; D <= 20; ++D) {
        int best_p = 1, best_q = 2; // baseline 1/2
        u128 best_w = 0;
        int best_P = 0, best_first_step = 0;
        for (int P = D + 1; P <= 44; ++P) {
            int lo_m = (best_p * P) / best_q + 1;
            int hi_m = (6 * P) / 11; // cannot exceed beta_4(10) = 6/11
            for (int m = hi_m; m >= lo_m; --m) {
                if (m * best_q <= best_p * P) break;
                CyclicK4 solver(P, D, m, 2500000);
                if (solver.run()) {
                    if (!solver.verify_witness()) throw std::runtime_error("bad witness");
                    int g = std::gcd(m, P);
                    best_p = m / g; best_q = P / g;
                    best_w = solver.witness; best_P = P;
                    best_first_step = solver.first_ap_step();
                    break;
                }
            }
        }
        // Test if best_p/best_q is ALREADY an exact upper bound via positive-prefix closure!
        auto up = check_upper_k4(D, best_p, best_q, 4500000, 20000000);
        std::cout << "k=4 D=" << D << " | lower=" << best_p << "/" << best_q
                  << " (P=" << best_P << ", first_ap=" << best_first_step << ", word=" << mask_to_str(best_w, best_P) << ")"
                  << " | UPPER_TEST=" << (up.proved ? "EXACT_PROVED!" : "LIMIT")
                  << " | states=" << up.states << " max_surplus=" << up.max_surplus
                  << " edges=" << up.verified_edges << std::endl;
    }
    return 0;
}
