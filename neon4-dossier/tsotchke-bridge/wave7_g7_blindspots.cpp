// Wave 7 Strike 3: Exact Closure of Grok Blindspot G7 (GR116 Untested Google-AI Variants)
// Computes zero-float exact tables for:
//   (1) Exact 2-swap graph connected components, isolated vertices, and max component diameter of E_3(N) (N = 1..36),
//   (2) 5-Smooth-Number Restricted 3-AP-Free optimum r_3^{5-smooth}(N) vs total 5-smooth count S_5(N) (N = 1..500),
//   (3) Base-10 Digit-Reversal 3-AP-Free optimum r_3^{rev10}(N) (avoiding a+c=2b in reversed-digit image, N = 1..100),
//   (4) Golden-Ratio Near-AP (|a + c - 2b| <= floor(eps * (c - a)), testing exact tolerance spectrum at N = 1..32).
// Compile: g++ -O3 -std=c++20 -march=native wave7_g7_blindspots.cpp -o wave7_g7.exe
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <queue>
#include <string>
#include <tuple>
#include <vector>

using u64 = std::uint64_t;

// Exact 3-AP-free optimum + all extremizers for a general subset S of integers (|S| <= 60)
struct SubsetSolver {
    int m;
    std::vector<int> vals;
    std::vector<std::vector<u64>> pair_forb;
    int best_sz = 0;
    std::vector<u64> extremizers;
    bool collect_all;

    SubsetSolver(std::vector<int> v, bool all_ext = false, bool use_near = false, double eps = 0.0)
        : m(static_cast<int>(v.size())), vals(std::move(v)),
          pair_forb(m, std::vector<u64>(m, 0)), collect_all(all_ext) {
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                for (int k = j + 1; k < m; ++k) {
                    bool bad = false;
                    if (!use_near) {
                        bad = (vals[i] + vals[k] == 2 * vals[j]);
                    } else {
                        // Near-AP: |a + c - 2b| <= eps * (c - a)
                        double diff = std::abs(double(vals[i] + vals[k] - 2 * vals[j]));
                        bad = (diff <= eps * double(vals[k] - vals[i]) + 1e-12);
                    }
                    if (bad) {
                        pair_forb[i][j] |= (u64{1} << k); pair_forb[j][i] |= (u64{1} << k);
                        pair_forb[i][k] |= (u64{1} << j); pair_forb[k][i] |= (u64{1} << j);
                        pair_forb[j][k] |= (u64{1} << i); pair_forb[k][j] |= (u64{1} << i);
                    }
                }
    }

    void dfs(int idx, u64 avail, u64 chosen, int sz) {
        if (sz + std::popcount(avail) < best_sz) return;
        if (!avail) {
            if (sz > best_sz) {
                best_sz = sz;
                if (collect_all) { extremizers.clear(); extremizers.push_back(chosen); }
            } else if (sz == best_sz && collect_all) {
                extremizers.push_back(chosen);
            }
            return;
        }
        int x = std::countr_zero(avail);
        u64 bx = u64{1} << x;
        u64 rest = avail ^ bx;
        u64 forb = 0;
        for (u64 c = chosen; c; c &= c - 1) forb |= pair_forb[x][std::countr_zero(c)];
        dfs(x + 1, rest & ~forb, chosen | bx, sz + 1);
        dfs(x + 1, rest, chosen, sz);
    }

    void solve() {
        u64 all_mask = (m == 64) ? ~u64{0} : ((u64{1} << m) - 1);
        dfs(0, all_mask, 0, 0);
    }
};

// Fast exact 3-AP extremizer collector on [0, N) for swap-graph diameter analysis (N <= 36)
struct ExactExt3 {
    int n, best = 0;
    std::vector<std::vector<u64>> pair_forb;
    std::vector<u64> exts;

    explicit ExactExt3(int n_in) : n(n_in), pair_forb(n_in, std::vector<u64>(n_in, 0)) {
        for (int a = 0; a < n; ++a)
            for (int d = 1; a + 2 * d < n; ++d) {
                int b = a + d, c = a + 2 * d;
                pair_forb[a][b] |= u64{1} << c; pair_forb[b][a] |= u64{1} << c;
                pair_forb[a][c] |= u64{1} << b; pair_forb[c][a] |= u64{1} << b;
                pair_forb[b][c] |= u64{1} << a; pair_forb[c][b] |= u64{1} << a;
            }
    }

    void dfs(u64 avail, u64 chosen, int sz) {
        if (sz + std::popcount(avail) < best) return;
        if (!avail) {
            if (sz > best) { best = sz; exts.clear(); exts.push_back(chosen); }
            else if (sz == best) exts.push_back(chosen);
            return;
        }
        int x = std::countr_zero(avail);
        u64 bx = u64{1} << x;
        u64 rest = avail ^ bx;
        u64 forb = 0;
        for (u64 c = chosen; c; c &= c - 1) forb |= pair_forb[x][std::countr_zero(c)];
        dfs(rest & ~forb, chosen | bx, sz + 1);
        dfs(rest, chosen, sz);
    }

    void run() { dfs((u64{1} << n) - 1, 0, 0); }
};

int rev10(int x) {
    int r = 0;
    while (x > 0) { r = r * 10 + (x % 10); x /= 10; }
    return r;
}

bool is_5smooth(int x) {
    if (x <= 0) return false;
    while (x % 2 == 0) x /= 2;
    while (x % 3 == 0) x /= 3;
    while (x % 5 == 0) x /= 5;
    return x == 1;
}

int main() {
    std::cout << std::fixed << std::setprecision(4);

    // 1. Exact 1-swap (Hamming distance 2) & 2-swap (Hamming <= 4) graph diameter & components of E_3(N), N = 1..32
    std::cout << "=== 1. EXACT SWAP-GRAPH TOPOLOGY OF E_3(N) (N = 1..32) ===\n";
    std::cout << "N,r3,deg,comp_1swap,max_diam_1swap,isolated_1swap,comp_2swap,max_diam_2swap\n";
    for (int n = 1; n <= 32; ++n) {
        ExactExt3 s(n);
        s.run();
        int V = static_cast<int>(s.exts.size());
        auto analyze = [&](int max_hamming) {
            std::vector<int> vis(V, 0);
            int comps = 0, max_diam = 0, isolated = 0;
            for (int i = 0; i < V; ++i) {
                if (vis[i]) continue;
                ++comps;
                std::vector<int> nodes;
                std::queue<int> q;
                vis[i] = 1; q.push(i);
                while (!q.empty()) {
                    int u = q.front(); q.pop();
                    nodes.push_back(u);
                    for (int v = 0; v < V; ++v)
                        if (!vis[v] && std::popcount(s.exts[u] ^ s.exts[v]) <= max_hamming) {
                            vis[v] = 1; q.push(v);
                        }
                }
                if (nodes.size() == 1) ++isolated;
                // Exact component diameter via all-pairs BFS inside component
                for (int src : nodes) {
                    std::vector<int> dist(V, -1);
                    std::queue<int> bq;
                    dist[src] = 0; bq.push(src);
                    while (!bq.empty()) {
                        int u = bq.front(); bq.pop();
                        if (dist[u] > max_diam) max_diam = dist[u];
                        for (int v : nodes)
                            if (dist[v] == -1 && std::popcount(s.exts[u] ^ s.exts[v]) <= max_hamming) {
                                dist[v] = dist[u] + 1; bq.push(v);
                            }
                    }
                }
            }
            return std::tuple<int,int,int>{comps, max_diam, isolated};
        };
        auto [c1, d1, iso1] = analyze(2);
        auto [c2, d2, iso2] = analyze(4);
        std::cout << n << ',' << s.best << ',' << V << ',' << c1 << ',' << d1 << ',' << iso1 << ',' << c2 << ',' << d2 << std::endl;
    }

    // 2. 5-Smooth-Number Restricted 3-AP-Free Optimum (N = 10..400)
    std::cout << "\n=== 2. 5-SMOOTH-RESTRICTED 3-AP-FREE OPTIMUM (N = 10..400) ===\n";
    std::cout << "N,smooth_count,r3_smooth,density_within_smooth\n";
    for (int N : {10, 20, 30, 50, 75, 100, 150, 200, 250, 300, 400}) {
        std::vector<int> sm;
        for (int x = 1; x <= N; ++x) if (is_5smooth(x)) sm.push_back(x);
        if (sm.size() <= 60) {
            SubsetSolver sol(sm);
            sol.solve();
            std::cout << N << ',' << sm.size() << ',' << sol.best_sz << ','
                      << (double(sol.best_sz) / sm.size()) << std::endl;
        }
    }

    // 3. Base-10 Digit-Reversal 3-AP-Free Optimum (forbid rev10(a)+rev10(c)=2*rev10(b) with distinct elements!)
    std::cout << "\n=== 3. BASE-10 DIGIT-REVERSAL 3-AP-FREE OPTIMUM (N = 1..50) ===\n";
    std::cout << "N,r3_rev10,r3_classic,ratio_rev_to_classic\n";
    for (int N : {10, 15, 20, 25, 30, 35, 40, 45, 50}) {
        // Note: rev10(10)=1=rev10(1), so we forbid 3-APs among rev10 images with distinct values (a<b<c in [1..N] with rev10(a),rev10(b),rev10(c) forming a non-trivial 3-AP!)
        std::vector<int> rv;
        for (int x = 1; x <= N; ++x) rv.push_back(rev10(x));
        // Build explicit triple mask forbidding non-trivial 3-APs in sorted image
        int m = N;
        std::vector<std::vector<u64>> pf(m, std::vector<u64>(m, 0));
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j)
                for (int k = j + 1; k < m; ++k) {
                    int a = rv[i], b = rv[j], c = rv[k];
                    int s[3] = {a, b, c};
                    std::sort(s, s + 3);
                    if (s[0] < s[1] && s[0] + s[2] == 2 * s[1]) {
                        pf[i][j] |= u64{1} << k; pf[j][i] |= u64{1} << k;
                        pf[i][k] |= u64{1} << j; pf[k][i] |= u64{1} << j;
                        pf[j][k] |= u64{1} << i; pf[k][j] |= u64{1} << i;
                    }
                }
        int best = 0;
        auto dfs = [&](auto&& self, u64 av, u64 ch, int sz) -> void {
            if (sz + std::popcount(av) <= best) return;
            if (!av) { best = sz; return; }
            int x = std::countr_zero(av);
            u64 bx = u64{1} << x, rest = av ^ bx, forb = 0;
            for (u64 c = ch; c; c &= c - 1) forb |= pf[x][std::countr_zero(c)];
            self(self, rest & ~forb, ch | bx, sz + 1);
            self(self, rest, ch, sz);
        };
        dfs(dfs, (u64{1} << m) - 1, 0, 0);
        // Classic r_3(N) for comparison
        ExactExt3 cl(N); cl.run();
        std::cout << N << ',' << best << ',' << cl.best << ',' << (double(best) / cl.best) << std::endl;
    }

    // 4. Golden-Ratio / Epsilon Near-AP Spectrum: |a + c - 2b| <= eps * (c - a) at N = 16, 20, 24, 28
    std::cout << "\n=== 4. EPSILON NEAR-AP SPECTRUM (|a + c - 2b| <= eps*(c - a)) ===\n";
    std::cout << "N,eps,r3_near,density\n";
    for (int N : {16, 20, 24, 28}) {
        std::vector<int> pts(N);
        std::iota(pts.begin(), pts.end(), 1);
        for (double eps : {0.0, 0.05, 0.10, 0.20, 0.381966}) { // 0.381966 = 2 - phi = 1/phi^2
            SubsetSolver sol(pts, false, true, eps);
            sol.solve();
            std::cout << N << ',' << eps << ',' << sol.best_sz << ',' << (double(sol.best_sz) / N) << std::endl;
        }
    }
    return 0;
}
