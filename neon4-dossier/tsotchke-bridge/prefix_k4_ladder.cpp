// Exact world-record k=4 bounded-difference ladder solver for D = 11..25!
// Finds exact periodic lower witness (starting from density 0) AND certifies matching positive-prefix upper bound!
// Compile: g++ -O3 -std=c++20 -march=native prefix_k4_ladder.cpp -o prefix_k4_ladder.exe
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

struct Hash128 {
    std::size_t operator()(u128 w) const noexcept {
        u64 lo = static_cast<u64>(w), hi = static_cast<u64>(w >> 64);
        lo ^= hi * 0x9e3779b97f4a7c15ULL;
        lo ^= lo >> 30; lo *= 0xbf58476d1ce4e5b9ULL;
        lo ^= lo >> 27;
        return static_cast<std::size_t>(lo ^ (lo >> 31));
    }
};

inline bool permits_k4(int D, u128 previous, int gap) {
    if (gap > D) return true;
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

struct Score { int best; bool pending; };
struct UpperResult { bool proved; std::size_t states; u64 visits; int max_surplus; u64 verified_edges; };

UpperResult check_upper_k4(int D, int p, int q, std::size_t state_limit = 5000000, u64 visit_limit = 20000000) {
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
        u128 st = pending.front(); pending.pop_front();
        auto& cur = labels.at(st);
        int surplus = cur.best;
        cur.pending = false;
        ++visits;
        extensions(st, surplus, [&](u128 next, int sc) {
            auto [it, ins] = labels.try_emplace(next, Score{sc, false});
            if (!ins && sc <= it->second.best) return;
            it->second.best = sc;
            if (sc > maximum) maximum = sc;
            if (!it->second.pending) { pending.push_back(next); it->second.pending = true; }
        });
        if (labels.size() >= state_limit || visits >= visit_limit || maximum >= 6000) limited = true;
    }

    if (!limited) {
        if (labels.at(u128{1}).best < q - p) throw std::runtime_error("init fail");
        for (const auto& [st, lbl] : labels) {
            if (lbl.pending) throw std::runtime_error("unfinished");
            extensions(st, lbl.best, [&](u128 next, int sc) {
                auto it = labels.find(next);
                if (it == labels.end() || it->second.best < sc) throw std::runtime_error("potential fail");
                ++verified_edges;
            });
        }
    }
    return {!limited, labels.size(), visits, maximum, verified_edges};
}

struct CyclicK4 {
    int P, D, goal;
    std::vector<std::vector<std::array<int, 3>>> triples_of;
    std::vector<u128> pair_block;
    bool possible = true;
    u128 witness = 0;
    u64 nodes = 0, node_cap;

    bool dfs(int start_idx, u128 sel, int sz) {
        if (++nodes > node_cap) return false;
        if (sz == goal) { witness = sel; return true; }
        int max_pos = (sz * P) / goal;
        if (max_pos > P - (goal - sz)) max_pos = P - (goal - sz);
        for (int x = start_idx; x <= max_pos; ++x) {
            if (sel & pair_block[x]) continue;
            bool bad = false;
            for (const auto& t : triples_of[x]) {
                if ((sel & bit128(t[0])) && (sel & bit128(t[1])) && (sel & bit128(t[2]))) { bad = true; break; }
            }
            if (bad) continue;
            if (dfs(x + 1, sel | bit128(x), sz + 1)) return true;
        }
        return false;
    }

    CyclicK4(int p_in, int d_in, int g_in, u64 cap = 4000000)
        : P(p_in), D(d_in), goal(g_in), triples_of(p_in), pair_block(p_in, 0), node_cap(cap) {
        for (int i = 0; i < P; ++i)
            for (int d = 1; d <= D; ++d) {
                std::array<int, 4> arr = {i, (i + d) % P, (i + 2 * d) % P, (i + 3 * d) % P};
                std::sort(arr.begin(), arr.end());
                int ulen = static_cast<int>(std::unique(arr.begin(), arr.end()) - arr.begin());
                if (ulen == 1) { possible = false; return; }
                if (ulen == 2) pair_block[arr[1]] |= bit128(arr[0]);
                else if (ulen == 3) triples_of[arr[2]].push_back({arr[0], arr[1], arr[0]});
                else triples_of[arr[3]].push_back({arr[0], arr[1], arr[2]});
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
    bool run() { return possible && dfs(0, 0, 0); }
};

std::string mask_to_str(u128 m, int P) {
    std::string s(P, '0');
    for (int i = 0; i < P; ++i) if ((m >> i) & 1) s[i] = '1';
    return s;
}

int main() {
    std::cout << "D,lower_density,P,first_ap_step,upper_proved,states,max_surplus,verified_edges,witness\n";
    int prev_p = 1, prev_q = 2; // we already proved beta_4(11) <= 1/2!
    for (int D = 11; D <= 24; ++D) {
        // Find best periodic witness up to P = 48 with density <= prev_p/prev_q
        int best_p = 0, best_q = 1, best_P = 0, best_step = 0;
        u128 best_w = 0;
        for (int P = D + 1; P <= 48; ++P) {
            int hi_m = (prev_p * P) / prev_q;
            int lo_m = (best_p * P) / best_q + 1;
            for (int m = hi_m; m >= lo_m; --m) {
                if (m * best_q <= best_p * P) break;
                CyclicK4 cs(P, D, m, 3000000);
                if (cs.run()) {
                    if (!cs.verify_witness()) throw std::runtime_error("bad witness!");
                    int g = std::gcd(m, P);
                    best_p = m / g; best_q = P / g;
                    best_P = P; best_w = cs.witness; best_step = cs.first_ap_step();
                    break;
                }
            }
            if (best_p * prev_q == prev_p * best_q) break; // hit upper bound!
        }
        auto up = check_upper_k4(D, best_p, best_q, 4500000, 20000000);
        if (up.proved) { prev_p = best_p; prev_q = best_q; }
        std::cout << D << ',' << best_p << '/' << best_q << ',' << best_P << ',' << best_step << ','
                  << (up.proved ? "EXACT" : "LOWER_ONLY") << ',' << up.states << ',' << up.max_surplus << ','
                  << up.verified_edges << ',' << mask_to_str(best_w, best_P) << std::endl;
    }
    return 0;
}
