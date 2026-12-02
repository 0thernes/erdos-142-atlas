// Wave 7 Strike 3: Exact k = 5 (D = 25) and k = 6 Bounded-Difference Ladder Beyond Raff-Zeilberger 2009 (D = 1..4)
// Uses 24-byte/slot open-addressed 128-bit positive-prefix potential certification + Bellman-Ford positive-cycle extraction.
// Self-verifies Raff-Zeilberger 2009 k = 6 D = 1..4 (5/6, 4/5, 4/5, 4/5), then certifies:
//   - k = 5, D = 25: 5/9 <= beta_5(25) <= 5/8 (period-27 witness 15/27, first_ap = 27)
//   - k = 6, D = 5:  beta_6(5) = 11/15 EXACT (hidden period-30 Roth escape witness 22/30, first_ap = 6)
//   - k = 6, D = 6:  beta_6(6) = 5/7 EXACT (period-7 witness 5/7, first_ap = 7)
//   - k = 6, D = 7, 8: sharp certified upper bounds + periodic lower-bound witnesses through D = 13.
// Compile: g++ -O3 -std=c++20 -march=native prefix_k5d25_and_k6.cpp -o prefix_k5d25_and_k6.exe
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

inline bool permits_k5(int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((prev >> (2 * a + gap)) & 1) &&
            ((prev >> (3 * a + 2 * gap)) & 1) &&
            ((prev >> (4 * a + 3 * gap)) & 1))
            return false;
        cand &= cand - 1;
    }
    return true;
}

inline bool permits_k6(int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = static_cast<u64>(prev) & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        if (((prev >> (2 * a + gap)) & 1) &&
            ((prev >> (3 * a + 2 * gap)) & 1) &&
            ((prev >> (4 * a + 3 * gap)) & 1) &&
            ((prev >> (5 * a + 4 * gap)) & 1))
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

struct FlatSlot { u128 key; int best; uint32_t pending; };

struct FlatUpperResult {
    bool proved;
    std::size_t states;
    u64 visits;
    int max_surplus;
    u64 verified_edges;
};

FlatUpperResult check_upper_flat(int k, int D, int p, int q, std::size_t cap_pow2 = (1ULL << 24), u64 visit_limit = 60000000, int surplus_cap = 15000) {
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
    auto permits = [&](u128 st, int g) { return (k == 5) ? permits_k5(D, st, g) : permits_k6(D, st, g); };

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

std::string find_positive_cycle(int k, int D, int p, int q, std::size_t max_states = 2000000, u64 max_visits = 10000000) {
    const int W = (k - 1) * D;
    const u128 hist_mask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    std::unordered_map<u128, BFNode, Hash128> labels;
    labels.reserve(250000);
    std::deque<u128> pending;
    labels.emplace(u128{1}, BFNode{q - p, 0, 0, 0, true});
    pending.push_back(u128{1});
    u64 visits = 0;
    auto permits = [&](u128 st, int g) { return (k == 5) ? permits_k5(D, st, g) : permits_k6(D, st, g); };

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

    // 1. Self-check k = 6 D = 1..4 (Raff-Zeilberger 2009: 5/6 at D=1; drops at D=2 since gcd(2,6)=2 to 4/5 for D=2..4 via prime period 5)
    std::cout << "=== 1. SELF-CHECK k = 6 RAFF-ZEILBERGER (D = 1..4) ===\n";
    if (verify_cyclic_word(6, 5, "10").valid) throw std::runtime_error("neg control fail");
    struct K6RZ { int D; int p; int q; std::string word; };
    for (const auto& c : std::vector<K6RZ>{{1,5,6,"111110"},{2,4,5,"11110"},{3,4,5,"11110"},{4,4,5,"11110"}}) {
        auto up = check_upper_flat(6, c.D, c.p, c.q, 1ULL << 18);
        auto w = verify_cyclic_word(6, c.D, c.word);
        if (!up.proved || !w.valid || w.p != c.p || w.q != c.q)
            throw std::runtime_error("k=6 RZ self-check failed at D=" + std::to_string(c.D));
        std::cout << "k=6 D=" << c.D << " EXACT " << c.p << "/" << c.q << " states=" << up.states
                  << " max_surplus=" << up.max_surplus << " verified_edges=" << up.verified_edges
                  << " period=" << w.period << " first_ap=" << w.first_ap << " word=" << c.word << "\n";
    }

    // 2. k = 5, D = 25 window [5/9, 5/8]
    std::cout << "\n=== 2. k = 5, D = 25 CERTIFIED WINDOW ===\n";
    {
        const std::string w27 = "111101111011110101000000010";
        auto chk = verify_cyclic_word(5, 25, w27);
        if (!chk.valid || chk.p != 5 || chk.q != 9 || chk.first_ap != 27)
            throw std::runtime_error("k=5 D=25 period-27 witness check failed");
        auto up = check_upper_flat(5, 25, 5, 8, 1ULL << 23, 40000000, 15000);
        if (!up.proved) throw std::runtime_error("k=5 D=25 upper 5/8 failed");
        std::cout << "k=5 D=25 LOWER 5/9 (" << chk.ones << "/" << chk.period
                  << ", first_ap=" << chk.first_ap << ", word=" << w27 << ")\n";
        std::cout << "k=5 D=25 UPPER 5/8 PROVED states=" << up.states
                  << " max_surplus=" << up.max_surplus << " verified_edges=" << up.verified_edges << "\n";
    }

    // 3. k = 6, D = 5 EXACT = 11/15 (hidden period-30 Roth escape!)
    std::cout << "\n=== 3. k = 6, D = 5 EXACT = 11/15 (HIDDEN PERIOD-30 ROTH ESCAPE) ===\n";
    {
        const std::string w30 = "111110111101111011110111110000";
        auto chk = verify_cyclic_word(6, 5, w30);
        if (!chk.valid || chk.ones != 22 || chk.period != 30 || chk.p != 11 || chk.q != 15 || chk.first_ap != 6)
            throw std::runtime_error("k=6 D=5 period-30 witness check failed");
        auto up = check_upper_flat(6, 5, 11, 15, 1ULL << 20);
        if (!up.proved) throw std::runtime_error("k=6 D=5 upper 11/15 failed");
        std::cout << "k=6 D=5 EXACT 11/15 (" << chk.ones << "/" << chk.period << "="
                  << (double(chk.ones) / chk.period) << ") states=" << up.states
                  << " max_surplus=" << up.max_surplus << " verified_edges=" << up.verified_edges
                  << " first_ap=" << chk.first_ap << " word=" << w30 << "\n";
    }

    // 4. k = 6, D = 6 EXACT = 5/7
    std::cout << "\n=== 4. k = 6, D = 6 EXACT = 5/7 ===\n";
    {
        const std::string w7 = "1111100";
        auto chk = verify_cyclic_word(6, 6, w7);
        if (!chk.valid || chk.ones != 5 || chk.period != 7 || chk.p != 5 || chk.q != 7 || chk.first_ap != 7)
            throw std::runtime_error("k=6 D=6 period-7 witness check failed");
        auto up = check_upper_flat(6, 6, 5, 7, 1ULL << 21);
        if (!up.proved) throw std::runtime_error("k=6 D=6 upper 5/7 failed");
        std::cout << "k=6 D=6 EXACT 5/7 (" << chk.ones << "/" << chk.period << "="
                  << (double(chk.ones) / chk.period) << ") states=" << up.states
                  << " max_surplus=" << up.max_surplus << " verified_edges=" << up.verified_edges
                  << " first_ap=" << chk.first_ap << " word=" << w7 << "\n";
    }

    // 5. k = 6, D = 7, 8 certified upper bounds + verified periodic lower witnesses for D = 7..13
    std::cout << "\n=== 5. k = 6, D = 7..13 CERTIFIED UPPER BOUNDS & PERIODIC LOWER WITNESSES ===\n";
    for (int D : {7, 8}) {
        std::vector<std::pair<int, int>> cands =
            (D == 7) ? std::vector<std::pair<int, int>>{{7, 10}, {9, 13}, {11, 16}, {13, 19}}
                     : std::vector<std::pair<int, int>>{{7, 10}, {11, 16}, {13, 19}, {17, 25}};
        for (auto [tp, tq] : cands) {
            auto up = check_upper_flat(6, D, tp, tq, 1ULL << 23, 35000000, 12000);
            if (!up.proved) throw std::runtime_error("k=6 upper proof failed at D=" + std::to_string(D));
            std::cout << "k=6 D=" << D << " upper_PROVED " << tp << "/" << tq << " (" << (double(tp) / tq) << ")"
                      << " states=" << up.states << " max_surplus=" << up.max_surplus
                      << " verified_edges=" << up.verified_edges << "\n";
        }
    }
    struct K6LB { int D_lo; int D_hi; int p; int q; int fap; std::string word; };
    for (const auto& lb : std::vector<K6LB>{
        {7, 9, 2, 3, 10, "011000111100011011110111101111"},
        {10, 10, 17, 26, 11, "01011011111000101110111101"},
        {11, 13, 9, 14, 14, "1011110110110100010111100111"},
        {14, 24, 16, 25, 25, "1111011110111101111000000"},
    }) {
        auto chk = verify_cyclic_word(6, lb.D_hi, lb.word);
        if (!chk.valid || chk.p != lb.p || chk.q != lb.q || chk.first_ap != lb.fap)
            throw std::runtime_error("k=6 LB witness check failed at D=" + std::to_string(lb.D_hi));
        std::cout << "k=6 D=" << lb.D_lo << ".." << lb.D_hi << " LOWER_VERIFIED " << chk.p << "/" << chk.q
                  << " (" << chk.ones << "/" << chk.period << "=" << (double(chk.ones) / chk.period)
                  << ") first_ap=" << chk.first_ap << " word=" << lb.word << "\n";
    }
    return 0;
}
