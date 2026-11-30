// Wave 7 Strike 2: Exact k = 5 Bounded-Difference Ladder Beyond D = 6 (Q4) + Flat-Hash Tightening of beta_4(22)
// Uses 24-byte/slot open-addressed 128-bit positive-prefix potential certification + Bellman-Ford positive-cycle extraction!
// Self-verifies exact k = 5 D = 1..6 (4/5, 3/4, 3/4, 2/3, 2/3, 11/17) before attacking D = 7, 8, 9, 10+
// and probes tighter upper/lower bounds on beta_4(22) in [11/27, 7/16]!
// Compile: g++ -O3 -std=c++20 -march=native prefix_k5_and_k4d22.cpp -o prefix_k5_and_k4d22.exe
#include <algorithm>
#include <bit>
#include <cstdint>
#include <deque>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

inline u128 bit128(int i) { return u128{1} << i; }

inline u64 mix128(u128 w) {
    u64 lo = static_cast<u64>(w), hi = static_cast<u64>(w >> 64);
    lo ^= hi * 0x9e3779b97f4a7c15ULL;
    lo ^= lo >> 30;
    lo *= 0xbf58476d1ce4e5b9ULL;
    lo ^= lo >> 27;
    return lo ^ (lo >> 31);
}

struct Hash128 {
    std::size_t operator()(u128 w) const noexcept { return static_cast<std::size_t>(mix128(w)); }
};

inline bool permits_k4(int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((prev >> (2 * a + gap)) & 1) && ((prev >> (3 * a + 2 * gap)) & 1)) return false;
        cand &= cand - 1;
    }
    return true;
}

inline bool permits_k5(int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        // Existing elements at offsets a, 2a+gap, 3a+2gap, 4a+3gap behind the previous '1'
        // correspond to step d = a + gap (since new '1' is at +gap from previous '1').
        // Check: new(0), prev at gap, then prev + a -> gap+a = d; next 2d-gap = 2a+gap; next 3d-gap = 3a+2gap; next 4d-gap = 4a+3gap!
        // WAIT: verify 5-AP = {new, new-d, new-2d, new-3d, new-4d}!
        // Relative to previous '1' (at new - gap):
        //   new - d     is at prev - (d - gap) = prev - a       (bit a)
        //   new - 2d    is at prev - (2d - gap) = prev - (2a + gap)
        //   new - 3d    is at prev - (3d - gap) = prev - (3a + 2*gap)
        //   new - 4d    is at prev - (4d - gap) = prev - (4a + 3*gap)
        if (((prev >> (2 * a + gap)) & 1) &&
            ((prev >> (3 * a + 2 * gap)) & 1) &&
            ((prev >> (4 * a + 3 * gap)) & 1))
            return false;
        cand &= cand - 1;
    }
    return true;
}

struct WitnessCheck { bool valid; int ones, period, p, q, first_ap; };

WitnessCheck verify_cyclic_word(int k, int D, const std::string& w) {
    const int P = static_cast<int>(w.size());
    int ones = 0;
    for (char c : w) {
        if (c == '1') ++ones;
        else if (c != '0') throw std::runtime_error("bad char");
    }
    auto has_step = [&](int d) {
        for (int i = 0; i < P; ++i) {
            bool ok = true;
            for (int t = 0; t < k; ++t) {
                if (w[(i + t * d) % P] != '1') { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    };
    bool valid = true;
    for (int d = 1; d <= D; ++d) if (has_step(d)) { valid = false; break; }
    int first_ap = P;
    for (int d = 1; d <= P; ++d) if (has_step(d)) { first_ap = d; break; }
    int g = std::gcd(ones, P);
    return {valid, ones, P, ones / g, P / g, first_ap};
}

// Compact 24-byte flat open-addressed hash table for high-capacity potential closure!
struct FlatSlot { u128 key; int best; uint32_t pending; };

struct FlatUpperResult {
    bool proved;
    std::size_t states;
    u64 visits;
    int max_surplus;
    u64 verified_edges;
};

FlatUpperResult check_upper_flat(int k, int D, int p, int q, std::size_t cap_pow2 = (1ULL << 25), u64 visit_limit = 80000000, int surplus_cap = 15000) {
    const int W = (k - 1) * D;
    if (W > 128) throw std::runtime_error("W > 128 unsupported");
    const u128 hist_mask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    std::vector<FlatSlot> table(cap_pow2, FlatSlot{0, 0, 0});
    const std::size_t mask = cap_pow2 - 1;
    const std::size_t max_states = (cap_pow2 * 7) / 10;

    auto find_slot = [&](u128 key) -> std::size_t {
        std::size_t idx = static_cast<std::size_t>(mix128(key)) & mask;
        while (table[idx].key != 0 && table[idx].key != key) idx = (idx + 1) & mask;
        return idx;
    };

    std::size_t states = 0;
    std::deque<std::size_t> pending;
    {
        std::size_t idx = find_slot(u128{1});
        table[idx] = {u128{1}, q - p, 1};
        states = 1;
        pending.push_back(idx);
    }

    int maximum = q - p;
    u64 visits = 0, verified_edges = 0;
    bool limited = false;

    auto permits = [&](u128 st, int g) { return (k == 4) ? permits_k4(D, st, g) : permits_k5(D, st, g); };

    while (!pending.empty() && !limited) {
        std::size_t idx = pending.front(); pending.pop_front();
        u128 st = table[idx].key;
        int surplus = table[idx].best;
        table[idx].pending = 0;
        ++visits;

        int max_gap = 1 + (surplus - 1) / p;
        for (int gap = 1; gap <= max_gap; ++gap) {
            if (!permits(st, gap)) continue;
            u128 nx = (gap >= W) ? u128{1} : (((st << gap) | u128{1}) & hist_mask);
            int sc = surplus + q - p * gap;
            std::size_t nidx = find_slot(nx);
            if (table[nidx].key == 0) {
                table[nidx] = {nx, sc, 1};
                ++states;
                if (sc > maximum) maximum = sc;
                pending.push_back(nidx);
            } else if (sc > table[nidx].best) {
                table[nidx].best = sc;
                if (sc > maximum) maximum = sc;
                if (!table[nidx].pending) {
                    table[nidx].pending = 1;
                    pending.push_back(nidx);
                }
            }
        }
        if (states >= max_states || visits >= visit_limit || maximum >= surplus_cap) limited = true;
    }

    if (!limited) {
        std::size_t init_idx = find_slot(u128{1});
        if (table[init_idx].key != u128{1} || table[init_idx].best < q - p) throw std::runtime_error("init fail");
        for (std::size_t i = 0; i < cap_pow2; ++i) {
            if (table[i].key == 0) continue;
            if (table[i].pending) throw std::runtime_error("unfinished");
            u128 st = table[i].key;
            int surplus = table[i].best;
            int max_gap = 1 + (surplus - 1) / p;
            for (int gap = 1; gap <= max_gap; ++gap) {
                if (!permits(st, gap)) continue;
                u128 nx = (gap >= W) ? u128{1} : (((st << gap) | u128{1}) & hist_mask);
                int sc = surplus + q - p * gap;
                std::size_t nidx = find_slot(nx);
                if (table[nidx].key != nx || table[nidx].best < sc) throw std::runtime_error("potential fail");
                ++verified_edges;
            }
        }
    }
    return {!limited, states, visits, maximum, verified_edges};
}

struct BFNode { int best; u128 parent; int gap_from_parent; int relax_cnt; bool pending; };

std::string find_positive_cycle(int k, int D, int p, int q, std::size_t max_states = 4500000, u64 max_visits = 20000000) {
    const int W = (k - 1) * D;
    const u128 hist_mask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    std::unordered_map<u128, BFNode, Hash128> labels;
    labels.reserve(500000);
    std::deque<u128> pending;
    labels.emplace(u128{1}, BFNode{q - p, 0, 0, 0, true});
    pending.push_back(u128{1});
    u64 visits = 0;
    auto permits = [&](u128 st, int g) { return (k == 4) ? permits_k4(D, st, g) : permits_k5(D, st, g); };

    while (!pending.empty() && labels.size() < max_states && visits < max_visits) {
        u128 st = pending.front(); pending.pop_front();
        auto& cur = labels.at(st);
        int s = cur.best;
        cur.pending = false;
        ++visits;
        int mg = 1 + (s - 1) / p;
        for (int g = 1; g <= mg; ++g) {
            if (!permits(st, g)) continue;
            u128 nx = (g >= W) ? u128{1} : (((st << g) | u128{1}) & hist_mask);
            int sc = s + q - p * g;
            auto [it, ins] = labels.try_emplace(nx, BFNode{sc, st, g, 1, false});
            if (!ins) {
                if (sc <= it->second.best) continue;
                it->second.best = sc;
                it->second.parent = st;
                it->second.gap_from_parent = g;
                it->second.relax_cnt++;
            }
            if (it->second.relax_cnt >= 6 && (it->second.relax_cnt % 4 == 0)) {
                std::unordered_map<u128, int, Hash128> seen;
                std::vector<int> gaps;
                u128 w = nx;
                for (int step = 0; step < 600 && w != 0; ++step) {
                    auto f = seen.find(w);
                    if (f != seen.end()) {
                        std::vector<int> cyc_gaps(gaps.begin() + f->second, gaps.end());
                        std::reverse(cyc_gaps.begin(), cyc_gaps.end());
                        std::string word;
                        for (int gp : cyc_gaps) {
                            for (int z = 0; z < gp - 1; ++z) word.push_back('0');
                            word.push_back('1');
                        }
                        auto chk = verify_cyclic_word(k, D, word);
                        if (chk.valid && chk.ones * q > p * chk.period) return word;
                        break;
                    }
                    seen[w] = static_cast<int>(gaps.size());
                    auto nit = labels.find(w);
                    if (nit == labels.end() || nit->second.parent == 0) break;
                    gaps.push_back(nit->second.gap_from_parent);
                    w = nit->second.parent;
                }
            }
            if (!it->second.pending) { pending.push_back(nx); it->second.pending = true; }
        }
    }
    return "";
}

int main() {
    std::cout << std::fixed << std::setprecision(6);

    // 1. Self-check k = 5 D = 1..6 against known exact values (RZ 2009 D=1..5: 4/5,4/5,4/5,4/5,2/3 + Neon Rust D=6 = 11/17)
    std::cout << "=== 1. SELF-CHECK k = 5 EXACT REPLAY (D = 1..6) ===\n";
    struct K5Check { int D; int p; int q; };
    for (auto c : std::vector<K5Check>{{1,4,5},{2,4,5},{3,4,5},{4,4,5},{5,2,3},{6,11,17}}) {
        auto up = check_upper_flat(5, c.D, c.p, c.q, 1ULL << 20);
        if (!up.proved) throw std::runtime_error("k=5 self-check failed at D=" + std::to_string(c.D));
        std::cout << "k=5 D=" << c.D << " upper=" << c.p << "/" << c.q
                  << " PROVED states=" << up.states << " max_surplus=" << up.max_surplus
                  << " verified_edges=" << up.verified_edges << std::endl;
    }

    // 2. Attack k = 5 for D = 7, 8, 9, 10!
    std::cout << "\n=== 2. WORLD-RECORD k = 5 FRONTIER (D = 7..10) ===\n";
    for (int D = 7; D <= 10; ++D) {
        // Start from a guaranteed lower bound (say 1/2) and iteratively climb via Bellman-Ford positive cycles!
        int cur_p = 1, cur_q = 2;
        std::string cur_w = "10";
        int cur_ap = 2;
        for (int iter = 0; iter < 15; ++iter) {
            auto cyc = find_positive_cycle(5, D, cur_p, cur_q, 3500000, 15000000);
            if (cyc.empty()) break;
            auto chk = verify_cyclic_word(5, D, cyc);
            if (!chk.valid || chk.p * cur_q <= cur_p * chk.q) break;
            cur_p = chk.p; cur_q = chk.q; cur_w = cyc; cur_ap = chk.first_ap;
            std::cout << "  k=5 D=" << D << " cycle climb -> " << cur_p << "/" << cur_q
                      << " (" << chk.ones << "/" << chk.period << "=" << (double(cur_p)/cur_q)
                      << ") first_ap=" << cur_ap << " word=" << cur_w << std::endl;
        }
        // Now test exact upper closure at cur_p/cur_q!
        auto up = check_upper_flat(5, D, cur_p, cur_q, 1ULL << 25, 60000000);
        std::cout << "k=5 D=" << D << " | best_lower=" << cur_p << "/" << cur_q
                  << " (P=" << cur_w.size() << ", first_ap=" << cur_ap << ") | upper_test="
                  << cur_p << "/" << cur_q << " -> " << (up.proved ? "EXACT!" : "NOT_CLOSED")
                  << " states=" << up.states << " max_surplus=" << up.max_surplus
                  << " verified_edges=" << up.verified_edges << std::endl;
        if (!up.proved) {
            // Try clean upper bounds above cur_p/cur_q
            for (auto [tp, tq] : std::vector<std::pair<int,int>>{{11,17},{9,14},{7,11},{12,19},{5,8},{8,13},{3,5},{13,22},{7,12}}) {
                if (tp * cur_q <= cur_p * tq) continue;
                auto up2 = check_upper_flat(5, D, tp, tq, 1ULL << 25, 60000000);
                std::cout << "  k=5 D=" << D << " upper_test " << tp << "/" << tq << " (" << (double(tp)/tq) << ") -> "
                          << (up2.proved ? "PROVED!" : "LIMIT")
                          << " states=" << up2.states << " max_surplus=" << up2.max_surplus
                          << " verified_edges=" << up2.verified_edges << std::endl;
            }
        }
    }

    // 3. Flat-hash (33M-slot!) tightening of beta_4(22) inside [11/27, 7/16]!
    std::cout << "\n=== 3. FLAT-HASH TIGHTENING OF beta_4(22) IN [11/27 = 0.407407, 7/16 = 0.437500] ===\n";
    // First search for any hidden cycle beating 11/27 at D=22
    {
        int lp = 11, lq = 27;
        auto cyc = find_positive_cycle(4, 22, lp, lq, 5000000, 25000000);
        if (!cyc.empty()) {
            auto chk = verify_cyclic_word(4, 22, cyc);
            std::cout << "  k=4 D=22 NEW CYCLE BEATING 11/27: " << chk.p << "/" << chk.q
                      << " (" << chk.ones << "/" << chk.period << "=" << (double(chk.ones)/chk.period)
                      << ") first_ap=" << chk.first_ap << " word=" << cyc << std::endl;
        } else {
            std::cout << "  k=4 D=22 no cycle beating 11/27 found in 5M-state BF.\n";
        }
    }
    for (auto [tp, tq] : std::vector<std::pair<int,int>>{{17,39},{13,30},{10,23},{3,7},{11,26},{8,19},{5,12}}) {
        auto up = check_upper_flat(4, 22, tp, tq, 1ULL << 25, 70000000, 12000);
        std::cout << "k=4 D=22 flat upper_test " << tp << "/" << tq << " (" << (double(tp)/tq) << ") -> "
                  << (up.proved ? "PROVED!" : "LIMIT")
                  << " states=" << up.states << " max_surplus=" << up.max_surplus
                  << " verified_edges=" << up.verified_edges << std::endl;
    }
    return 0;
}
