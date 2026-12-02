// Close k=6 Roth-Escape Cascade: beta_6(8), beta_6(10), beta_6(11), beta_6(12), beta_6(13)
// + Tighten beta_3(52) < 11/48 and beta_5(25) < 11/18 using 24-byte compact open-addressed hash table!
// Compile: g++ -O3 -std=c++20 -march=native -static beta_k6_and_d52.cpp -o beta_k6_and_d52.exe
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <deque>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

inline u128 bit128(int i) { return u128{1} << i; }
inline u64 mix128(u128 w) {
    u64 lo = (u64)w, hi = (u64)(w >> 64);
    lo ^= hi * 0x9e3779b97f4a7c15ULL;
    lo ^= lo >> 30; lo *= 0xbf58476d1ce4e5b9ULL;
    lo ^= lo >> 27; return lo ^ (lo >> 31);
}

inline bool permits_k(int k, int D, u128 prev, int gap) {
    if (gap > D) return true;
    int max_a = D - gap;
    u64 cand = (u64)prev & ((max_a >= 63) ? ~u64{0} : ((u64{1} << (max_a + 1)) - 1));
    while (cand) {
        int a = std::countr_zero(cand);
        bool hit = true;
        for (int t = 2; t < k; ++t) {
            if (!((prev >> (t * a + (t - 1) * gap)) & 1)) { hit = false; break; }
        }
        if (hit) return false;
        cand &= cand - 1;
    }
    return true;
}

bool verify_periodic(int k, int D, const std::string& w, int& first_ap) {
    int P = (int)w.size();
    first_ap = P;
    for (int d = 1; d <= P; ++d) {
        for (int i = 0; i < P; ++i) {
            bool all1 = true;
            for (int t = 0; t < k; ++t) {
                if (w[(i + t * d) % P] != '1') { all1 = false; break; }
            }
            if (all1) { first_ap = d; return d > D; }
        }
    }
    return true;
}

struct BFSlot {
    u128 key;
    int best;
    int parent_idx;
    uint16_t gap_from_parent;
    uint16_t relax_cnt;
    uint8_t pending;
};

struct Res {
    bool proved, found_cycle;
    int cyc_ones, cyc_len, cyc_fap;
    std::string cyc_word;
    size_t states;
    u64 visits, edges;
    int max_surplus;
    double sec;
};

Res run_bf(int k, int D, int p, int q, int cap_bits, u64 visit_lim, int scap, int cyc_every = 3) {
    auto t0 = std::chrono::steady_clock::now();
    const int W = (k - 1) * D;
    const u128 hmask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    const size_t cap = 1ULL << cap_bits;
    const size_t mask = cap - 1;
    const size_t max_st = (cap * 7) / 10;
    std::vector<BFSlot> tab(cap, BFSlot{0, 0, -1, 0, 0, 0});
    auto find_slot = [&](u128 key) -> size_t {
        size_t i = (size_t)mix128(key) & mask;
        while (tab[i].key != 0 && tab[i].key != key) i = (i + 1) & mask;
        return i;
    };
    size_t states = 1;
    std::deque<int> pend;
    { size_t i = find_slot(u128{1}); tab[i] = {u128{1}, q - p, -1, 0, 0, 1}; pend.push_back((int)i); }
    int mx = q - p; u64 vis = 0, edges = 0;

    auto extract_cyc = [&](int start) -> std::string {
        std::unordered_map<int, int> seen;
        std::vector<int> path;
        int cur = start;
        for (int step = 0; step < 6000 && cur >= 0; ++step) {
            auto it = seen.find(cur);
            if (it != seen.end()) {
                std::string w;
                for (int j = (int)path.size() - 1; j >= it->second; --j) {
                    int g = tab[path[j]].gap_from_parent;
                    if (g <= 0) return "";
                    w.append(g - 1, '0');
                    w.push_back('1');
                }
                return w;
            }
            seen[cur] = (int)path.size();
            path.push_back(cur);
            cur = tab[cur].parent_idx;
        }
        return "";
    };

    bool lim = false;
    while (!pend.empty() && !lim) {
        int idx = pend.front(); pend.pop_front();
        u128 st = tab[idx].key; int sur = tab[idx].best;
        tab[idx].pending = 0; ++vis;
        int mg = 1 + (sur - 1) / p;
        for (int g = 1; g <= mg; ++g) {
            if (!permits_k(k, D, st, g)) continue;
            u128 nx = (g >= W) ? u128{1} : (((st << g) | u128{1}) & hmask);
            int sc = sur + q - p * g;
            size_t ni = find_slot(nx);
            if (tab[ni].key == 0) {
                tab[ni] = {nx, sc, idx, (uint16_t)g, 1, 1};
                ++states; if (sc > mx) mx = sc;
                pend.push_back((int)ni);
            } else if (sc > tab[ni].best) {
                tab[ni].best = sc;
                tab[ni].parent_idx = idx;
                tab[ni].gap_from_parent = (uint16_t)g;
                tab[ni].relax_cnt++;
                if (sc > mx) mx = sc;
                if (cyc_every > 0 && tab[ni].relax_cnt >= cyc_every && (tab[ni].relax_cnt % cyc_every == 0)) {
                    std::string w = extract_cyc((int)ni);
                    if (!w.empty()) {
                        int fap = 0;
                        if (verify_periodic(k, D, w, fap)) {
                            int ones = (int)std::count(w.begin(), w.end(), '1');
                            int P = (int)w.size();
                            if ((int64_t)ones * q > (int64_t)p * P) {
                                double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                                return {false, true, ones, P, fap, w, states, vis, 0, mx, sec};
                            }
                        }
                    }
                }
                if (!tab[ni].pending) { tab[ni].pending = 1; pend.push_back((int)ni); }
            }
        }
        if (states >= max_st || vis >= visit_lim || mx >= scap) lim = true;
    }
    if (!lim) {
        for (size_t i = 0; i < cap; ++i) {
            if (tab[i].key == 0) continue;
            u128 st = tab[i].key; int sur = tab[i].best;
            int mg = 1 + (sur - 1) / p;
            for (int g = 1; g <= mg; ++g) {
                if (!permits_k(k, D, st, g)) continue;
                u128 nx = (g >= W) ? u128{1} : (((st << g) | u128{1}) & hmask);
                int sc = sur + q - p * g;
                size_t ni = find_slot(nx);
                if (tab[ni].key != nx || tab[ni].best < sc) { lim = true; break; }
                ++edges;
            }
            if (lim) break;
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return {!lim, false, 0, 0, 0, "", states, vis, edges, mx, sec};
}

struct FlatSlot { u128 key; int best; uint32_t pending; };

Res run_flat_upper(int k, int D, int p, int q, int cap_bits, u64 visit_lim, int scap) {
    auto t0 = std::chrono::steady_clock::now();
    const int W = (k - 1) * D;
    const u128 hmask = (W == 128) ? ~u128{0} : (bit128(W) - 1);
    const size_t cap = 1ULL << cap_bits;
    const size_t mask = cap - 1;
    const size_t max_st = (cap * 7) / 10;
    std::vector<FlatSlot> tab(cap, FlatSlot{0, 0, 0});
    auto find_slot = [&](u128 key) -> size_t {
        size_t i = (size_t)mix128(key) & mask;
        while (tab[i].key != 0 && tab[i].key != key) i = (i + 1) & mask;
        return i;
    };
    size_t states = 1;
    std::deque<size_t> pend;
    { size_t i = find_slot(u128{1}); tab[i] = {u128{1}, q - p, 1}; pend.push_back(i); }
    int mx = q - p; u64 vis = 0, edges = 0; bool lim = false;
    while (!pend.empty() && !lim) {
        size_t idx = pend.front(); pend.pop_front();
        u128 st = tab[idx].key; int sur = tab[idx].best;
        tab[idx].pending = 0; ++vis;
        int mg = 1 + (sur - 1) / p;
        for (int g = 1; g <= mg; ++g) {
            if (!permits_k(k, D, st, g)) continue;
            u128 nx = (g >= W) ? u128{1} : (((st << g) | u128{1}) & hmask);
            int sc = sur + q - p * g;
            size_t ni = find_slot(nx);
            if (tab[ni].key == 0) {
                tab[ni] = {nx, sc, 1}; ++states; if (sc > mx) mx = sc; pend.push_back(ni);
            } else if (sc > tab[ni].best) {
                tab[ni].best = sc; if (sc > mx) mx = sc;
                if (!tab[ni].pending) { tab[ni].pending = 1; pend.push_back(ni); }
            }
        }
        if (states >= max_st || vis >= visit_lim || mx >= scap) lim = true;
    }
    if (!lim) {
        for (size_t i = 0; i < cap; ++i) {
            if (tab[i].key == 0) continue;
            u128 st = tab[i].key; int sur = tab[i].best;
            int mg = 1 + (sur - 1) / p;
            for (int g = 1; g <= mg; ++g) {
                if (!permits_k(k, D, st, g)) continue;
                u128 nx = (g >= W) ? u128{1} : (((st << g) | u128{1}) & hmask);
                int sc = sur + q - p * g;
                size_t ni = find_slot(nx);
                if (tab[ni].key != nx || tab[ni].best < sc) { lim = true; break; }
                ++edges;
            }
            if (lim) break;
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return {!lim, false, 0, 0, 0, "", states, vis, edges, mx, sec};
}

void report(const char* tag, int k, int D, int p, int q, const Res& r) {
    std::cout << "[" << tag << "] k=" << k << " D=" << D << " target=" << p << "/" << q
              << " (" << std::fixed << std::setprecision(6) << double(p)/q << ") => ";
    if (r.proved) {
        std::cout << "PROVED UPPER! states=" << r.states << " M=" << r.max_surplus
                  << " edges=" << r.edges << " t=" << std::setprecision(3) << r.sec << "s\n";
    } else if (r.found_cycle) {
        int g = std::gcd(r.cyc_ones, r.cyc_len);
        std::cout << "*** CYCLE *** " << r.cyc_ones << "/" << r.cyc_len
                  << " = " << (r.cyc_ones/g) << "/" << (r.cyc_len/g)
                  << " (" << std::setprecision(6) << double(r.cyc_ones)/r.cyc_len
                  << ") first_ap=" << r.cyc_fap << " t=" << std::setprecision(3) << r.sec << "s\n"
                  << "    word=" << r.cyc_word << "\n";
    } else {
        std::cout << "LIMIT states=" << r.states << " vis=" << r.visits << " M=" << r.max_surplus
                  << " t=" << std::setprecision(3) << r.sec << "s\n";
    }
    std::cout << std::flush;
}

int main() {
    // 1. CLOSE beta_6(8) EXACTLY! Start from 121/180 and ascend any cycle until PROVED UPPER!
    {
        int p = 121, q = 180;
        for (int iter = 0; iter < 6; ++iter) {
            auto r = run_bf(6, 8, p, q, 25, 60000000, 20000, 3);
            report("k6D8", 6, 8, p, q, r);
            if (r.proved) break;
            if (r.found_cycle) {
                int g = std::gcd(r.cyc_ones, r.cyc_len);
                p = r.cyc_ones / g; q = r.cyc_len / g;
            } else break;
        }
    }
    // 2. CLOSE beta_6(10), beta_6(11), beta_6(12), beta_6(13)!
    for (int D : {10, 11, 12, 13}) {
        int p = (D == 10) ? 17 : 9;
        int q = (D == 10) ? 26 : 14;
        for (int iter = 0; iter < 5; ++iter) {
            auto r = run_bf(6, D, p, q, 25, 40000000, 15000, 3);
            report("k6_ext", 6, D, p, q, r);
            if (r.proved) break;
            if (r.found_cycle) {
                int g = std::gcd(r.cyc_ones, r.cyc_len);
                p = r.cyc_ones / g; q = r.cyc_len / g;
            } else break;
        }
    }
    // 3. TIGHTEN beta_3(52) STRICTLY BELOW 11/48 (0.229167) with 1<<27 (134M slots = 3.2 GB RAM)!
    for (auto [p, q] : std::vector<std::pair<int,int>>{{5, 22}, {9, 40}, {2, 9}}) {
        auto r = run_flat_upper(3, 52, p, q, 27, 150000000, 8000);
        report("k3D52", 3, 52, p, q, r);
        if (!r.proved) break;
    }
    // 4. TIGHTEN beta_5(25) STRICTLY BELOW 11/18 (0.611111) with 1<<27!
    for (auto [p, q] : std::vector<std::pair<int,int>>{{17, 28}, {3, 5}}) {
        auto r = run_flat_upper(5, 25, p, q, 27, 150000000, 8000);
        report("k5D25", 5, 25, p, q, r);
        if (!r.proved) break;
    }
    return 0;
}
