// SPDX-License-Identifier: Apache-2.0
// Exact parity-split bitmask solver for 4-distinct-term arithmetic progressions
// in order-64 abelian groups with a cyclic factor of order >= 8 (Z_64, Z_4 x Z_16, Z_8^2).
//
// Method:
//   Split G = Z_{m0} x Z_{m1} (with m0 * m1 = 64, m1 even) by parity of the second
//   coordinate y mod 2 into two index-2 cosets H0 (y even) and H1 (y odd), each of
//   size 32 and isomorphic to Z_{m0} x Z_{m1/2}.
//   Every 4-distinct-term AP {(x + i*dx, y + i*dy) : i = 0,1,2,3} has either:
//     - dy even: all 4 points lie in H0 or all 4 lie in H1 (internal support), or
//     - dy odd:  exactly 2 points lie in H0 and 2 points lie in H1 (crossing support).
//   Translation by (0, 1) swaps H0 and H1 while preserving all 4-APs, so any 4-AP-free
//   subset S of size T satisfies max(|S cap H0|, |S cap H1|) >= ceil(T/2); WLOG
//   |S cap H0| >= ceil(T/2). Moreover, translations by (dx, 2*dy) act transitively on H0
//   while preserving both cosets and all 4-APs, so any nonempty S cap H0 can be
//   translated to contain (0, 0) (optional; verified both with and without this reduction
//   when --no-shift is passed).

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <functional>
#include <iomanip>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;

struct SolveResult {
    string name;
    int m0, m1;
    int total_aps;
    int int_aps;
    int cross_aps;
    int max_half;
    int exact_opt;
    vector<int> witness;
    uint64_t left_nodes;
    uint64_t right_nodes_unsat;
    double elapsed_sec;
};

SolveResult solve_group(const string& name, int m0, int m1, int min_half, bool use_shift_sym, int split_axis = 1) {
    auto t0 = chrono::steady_clock::now();
    assert(m0 * m1 == 64);
    assert((split_axis == 1 && m1 % 2 == 0) || (split_axis == 0 && m0 % 2 == 0));
    int h0 = m0 / 2, h1 = m1 / 2;

    auto half_of = [&](int x, int y) -> int { return (split_axis == 1) ? (y & 1) : (x & 1); };
    auto idx_of  = [&](int x, int y) -> int {
        return (split_axis == 1) ? (x * h1 + (y >> 1)) : ((x >> 1) * m1 + y);
    };
    auto orig_of = [&](int h, int idx) -> int {
        if (split_axis == 1) {
            int x = idx / h1, y2 = idx % h1;
            return x * m1 + (y2 * 2 + h);
        } else {
            int x2 = idx / m1, y = idx % m1;
            return (x2 * 2 + h) * m1 + y;
        }
    };

    // 1. Generate all distinct 4-distinct-term AP supports from the raw group definition.
    set<array<int, 4>> all_aps;
    for (int x = 0; x < m0; ++x)
    for (int y = 0; y < m1; ++y)
    for (int dx = 0; dx < m0; ++dx)
    for (int dy = 0; dy < m1; ++dy) {
        array<int, 4> p;
        for (int i = 0; i < 4; ++i) {
            int nx = (x + i * dx) % m0;
            int ny = (y + i * dy) % m1;
            p[i] = nx * m1 + ny;
        }
        sort(p.begin(), p.end());
        if (p[0] < p[1] && p[1] < p[2] && p[2] < p[3]) {
            all_aps.insert(p);
        }
    }

    // 2. Partition supports into internal-even, internal-odd, and 2+2 crossing.
    vector<uint32_t> int0, int1;
    vector<pair<uint32_t, uint32_t>> cross;
    for (const auto& p : all_aps) {
        uint32_t me = 0, mo = 0;
        for (int v : p) {
            int x = v / m1, y = v % m1;
            if (half_of(x, y) == 0) me |= (1u << idx_of(x, y));
            else                    mo |= (1u << idx_of(x, y));
        }
        int ce = __builtin_popcount(me), co = __builtin_popcount(mo);
        if (ce == 4)      int0.push_back(me);
        else if (co == 4) int1.push_back(mo);
        else {
            assert(ce == 2 && co == 2);
            cross.push_back({me, mo});
        }
    }
    assert(int0.size() == int1.size());

    // Precompute internal incidence lists for both halves.
    vector<vector<uint32_t>> inc0(32), inc1(32);
    for (uint32_t m : int0)
        for (int v = 0; v < 32; ++v)
            if (m & (1u << v)) inc0[v].push_back(m ^ (1u << v));
    for (uint32_t m : int1)
        for (int v = 0; v < 32; ++v)
            if (m & (1u << v)) inc1[v].push_back(m ^ (1u << v));

    // Precompute crossing pair bans indexed by even pair (u < v).
    vector<pair<uint8_t, uint8_t>> cross_by_even[32][32];
    for (auto [me, mo] : cross) {
        int u = __builtin_ctz(me);
        int v = __builtin_ctz(me ^ (1u << u));
        int a = __builtin_ctz(mo);
        int b = __builtin_ctz(mo ^ (1u << a));
        cross_by_even[u][v].push_back({static_cast<uint8_t>(a), static_cast<uint8_t>(b)});
    }

    // 3. Exhaustively enumerate all legal half-0 subsets of size >= min_half.
    //    If use_shift_sym is true, fix bit 0 in H0 (valid by H0-preserving translation).
    vector<uint32_t> heavy[33];
    uint64_t left_nodes = 0;
    function<void(int, uint32_t, uint32_t, int)> dfs_left =
        [&](int pos, uint32_t chosen, uint32_t banned, int sz) {
            left_nodes++;
            uint32_t tail = (pos == 32) ? 0u : (~0u << pos);
            int rem = __builtin_popcount((~banned) & tail);
            if (sz + rem < min_half) return;
            if (pos == 32) {
                heavy[sz].push_back(chosen);
                return;
            }
            if (!(banned & (1u << pos))) {
                uint32_t nbanned = banned;
                uint32_t nchosen = chosen | (1u << pos);
                for (uint32_t oth : inc0[pos]) {
                    uint32_t rem3 = oth & ~nchosen;
                    if (__builtin_popcount(rem3) == 1) nbanned |= rem3;
                }
                dfs_left(pos + 1, nchosen, nbanned, sz + 1);
            }
            if (!(use_shift_sym && pos == 0)) {
                dfs_left(pos + 1, chosen, banned, sz);
            }
        };
    dfs_left(0, 0u, 0u, 0);

    int max_h = 0;
    cout << name << ": aps=" << all_aps.size()
         << " int=" << int0.size() << "," << int1.size()
         << " cross=" << cross.size()
         << " shift_sym=" << (use_shift_sym ? "1" : "0") << "\n";
    for (int s = min_half; s <= 32; ++s) {
        if (!heavy[s].empty()) {
            cout << "  heavy[" << s << "]=" << heavy[s].size() << "\n";
            max_h = s;
        }
    }
    cout << "  left_nodes=" << left_nodes << " max_half=" << max_h << endl;

    // 4. Test total target sizes T from 2*max_h downward until the exact maximum is found.
    uint64_t last_unsat_nodes = 0;
    int exact_opt = -1;
    vector<int> best_wit;

    for (int T = 2 * max_h; T >= 2 * min_half - 1; --T) {
        int need_h0_min = (T + 1) / 2;
        if (need_h0_min < min_half) {
            cerr << "ERROR: min_half too large for T=" << T << "\n";
            exit(2);
        }
        bool found = false;
        uint32_t sol_e = 0, sol_o = 0;
        uint64_t right_nodes = 0;

        for (int s0 = max_h; s0 >= need_h0_min && !found; --s0) {
            int need_o = T - s0;
            for (uint32_t me : heavy[s0]) {
                uint32_t pair_ban[32] = {};
                int bits[32], nb = 0;
                uint32_t tmp = me;
                while (tmp) {
                    int b = __builtin_ctz(tmp);
                    bits[nb++] = b;
                    tmp &= tmp - 1;
                }
                for (int i = 0; i < nb; ++i)
                    for (int j = i + 1; j < nb; ++j)
                        for (auto [a, b] : cross_by_even[bits[i]][bits[j]]) {
                            pair_ban[a] |= (1u << b);
                            pair_ban[b] |= (1u << a);
                        }

                function<bool(uint32_t, uint32_t, int)> dfs_right =
                    [&](uint32_t chosen, uint32_t avail, int sz) -> bool {
                        right_nodes++;
                        if (sz >= need_o) { sol_e = me; sol_o = chosen; return true; }
                        int rem = __builtin_popcount(avail);
                        if (sz + rem < need_o) return false;
                        // Pick vertex in avail with highest conflict degree inside avail (fast pruning!)
                        uint32_t scan = avail;
                        int best_v = __builtin_ctz(scan);
                        int best_deg = -1;
                        while (scan) {
                            int v = __builtin_ctz(scan);
                            int deg = __builtin_popcount(pair_ban[v] & avail);
                            if (deg > best_deg) { best_deg = deg; best_v = v; }
                            scan &= scan - 1;
                        }
                        int v = best_v;
                        uint32_t rest = avail ^ (1u << v);
                        // Branch 1: pick v
                        uint32_t navail = rest & ~pair_ban[v];
                        uint32_t nchosen = chosen | (1u << v);
                        for (uint32_t oth : inc1[v]) {
                            uint32_t rem3 = oth & ~nchosen;
                            if (__builtin_popcount(rem3) == 1) navail &= ~rem3;
                        }
                        if (dfs_right(nchosen, navail, sz + 1)) return true;
                        // Branch 2: skip v
                        return dfs_right(chosen, rest, sz);
                    };

                if (dfs_right(0u, ~0u, 0)) {
                    found = true;
                    break;
                }
            }
        }

        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (found) {
            best_wit.clear();
            for (int i = 0; i < 32; ++i) {
                if (sol_e & (1u << i)) best_wit.push_back(orig_of(0, i));
                if (sol_o & (1u << i)) best_wit.push_back(orig_of(1, i));
            }
            sort(best_wit.begin(), best_wit.end());
            // Independently verify witness against every single 4-AP in all_aps.
            uint8_t inS[64] = {};
            for (int v : best_wit) inS[v] = 1;
            for (const auto& p : all_aps) {
                assert(!(inS[p[0]] && inS[p[1]] && inS[p[2]] && inS[p[3]]));
            }
            exact_opt = static_cast<int>(best_wit.size());
            assert(exact_opt == T);
            cout << "  T=" << T << " FOUND! verified 0 bad 4-APs | right_nodes=" << right_nodes
                 << " | t=" << fixed << setprecision(2) << dt << "s\n  witness:";
            for (int v : best_wit) cout << " " << v;
            cout << endl;
            return {name, m0, m1, static_cast<int>(all_aps.size()),
                    static_cast<int>(int0.size()), static_cast<int>(cross.size()),
                    max_h, exact_opt, best_wit, left_nodes, last_unsat_nodes, dt};
        } else {
            last_unsat_nodes = right_nodes;
            cout << "  T=" << T << " UNSAT (proved impossible) | right_nodes=" << right_nodes
                 << " | t=" << fixed << setprecision(2) << dt << "s" << endl;
        }
    }
    cerr << "ERROR: optimum below 2*min_half - 1\n";
    exit(3);
}

int main(int argc, char** argv) {
    bool use_shift = true;
    bool run_z8sq = false;
    bool run_xsplit = false;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--no-shift") use_shift = false;
        if (a == "--with-z8sq") run_z8sq = true;
        if (a == "--with-xsplit") run_xsplit = true;
    }
    auto r1 = solve_group("Z_64", 1, 64, 12, use_shift, 1);
    assert(r1.exact_opt == 24);
    auto r2 = solve_group("Z_4 x Z_16 (y-parity)", 4, 16, 13, use_shift, 1);
    assert(r2.exact_opt == 26);
    if (run_xsplit) {
        auto r3 = solve_group("Z_4 x Z_16 (x-parity)", 4, 16, 13, use_shift, 0);
        assert(r3.exact_opt == 26);
    }
    if (run_z8sq) {
        auto r4 = solve_group("Z_8^2", 8, 8, 14, use_shift, 1);
        assert(r4.exact_opt == 28);
    }
    return 0;
}
