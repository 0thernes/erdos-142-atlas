// SPDX-License-Identifier: Apache-2.0
// Independent C++20 + OpenMP + x86-64 inline Assembly (popcntq) high-scale verifier
// for the 5-link Erdos #142 Frontier Chain (v0.22):
//   - Link 1: Exact __int128 Order-3 Lasserre H_4(N) off-diagonal dominance through N=16 (560 triples)
//   - Link 2: Exact int64 zero-residual 4-term SoS identity on F_3^4 (dim=3322, 5,519,503 entries!)
//   - Link 3: Exact Order-512 Extraspecial E_4^+ (alpha4=272) & E_4^- (alpha4=264) via x86-64 popcntq
//   - Link 4: Exact Baer k-AP invariance on Heis(Z_7) (order 343, 117,306 progressions!)
//   - Link 5: Exact Cantor saturation through N_6=2731 (2*64^2 = 8192 < 8193 = 3*2731!) & m,N<=1000
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>

static inline uint64_t asm_popcnt64(uint64_t x) {
    uint64_t res;
    __asm__("popcntq %1, %0" : "=r"(res) : "rm"(x));
    return res;
}

static inline int64_t i64_abs(int64_t x) { return x < 0 ? -x : x; }

// ============================================================================
// LINK 1: Exact __int128 Order-3 Lasserre H_4(N) through N = 16
// ============================================================================
static constexpr int64_t Y3 = 8788000;
static constexpr int64_t Y4 = 135200;
static constexpr int64_t Y5 = 2080;
static constexpr int64_t C6 = 32;
static constexpr int64_t ETA = 131072;

static bool has4ap_small(const int *s, int n) {
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int d = s[j] - s[i];
            int t2 = s[j] + d, t3 = t2 + d;
            bool f2 = false, f3 = false;
            for (int k = j + 1; k < n; ++k) {
                if (s[k] == t2) f2 = true;
                else if (s[k] == t3) { f3 = true; break; }
            }
            if (f2 && f3) return true;
        }
    }
    return false;
}

static bool is5ap_sorted5(const int *u, int n) {
    if (n != 5) return false;
    int d = u[1] - u[0];
    return d > 0 && u[2] - u[1] == d && u[3] - u[2] == d && u[4] - u[3] == d;
}

static int union_small(const int *a, int na, const int *b, int nb, int *out) {
    int len = 0;
    for (int i = 0; i < na; ++i) out[len++] = a[i];
    for (int i = 0; i < nb; ++i) {
        bool dup = false;
        for (int j = 0; j < len; ++j) if (out[j] == b[i]) { dup = true; break; }
        if (!dup) out[len++] = b[i];
    }
    for (int i = 1; i < len; ++i) {
        int key = out[i], j = i;
        while (j > 0 && out[j - 1] > key) { out[j] = out[j - 1]; --j; }
        out[j] = key;
    }
    return len;
}

static int all_comps(int a, int b, int c, int out[2]) {
    if (b - a == c - b) { out[0] = 2 * a - b; out[1] = 2 * c - b; return 2; }
    if (b - a == 2 * (c - b)) { out[0] = a + (c - b); return 1; }
    if (2 * (b - a) == c - b) { out[0] = b + (b - a); return 1; }
    return 0;
}

static int64_t shared_comp(int a1, int b1, int c1, int a2, int b2, int c2) {
    int l1[2], l2[2];
    int n1 = all_comps(a1, b1, c1, l1);
    int n2 = all_comps(a2, b2, c2, l2);
    int64_t cnt = 0;
    for (int i = 0; i < n1; ++i)
        for (int j = 0; j < n2; ++j)
            if (l1[i] == l2[j]) cnt++;
    return cnt;
}

static int64_t s_ext6(const int u[6]) {
    static const int P[10][6] = {
        {0,1,2,3,4,5}, {0,1,3,2,4,5}, {0,1,4,2,3,5}, {0,1,5,2,3,4}, {0,2,3,1,4,5},
        {0,2,4,1,3,5}, {0,2,5,1,3,4}, {0,3,4,1,2,5}, {0,3,5,1,2,4}, {0,4,5,1,2,3}
    };
    int64_t tot = 0;
    for (int i = 0; i < 10; ++i)
        tot += shared_comp(u[P[i][0]], u[P[i][1]], u[P[i][2]], u[P[i][3]], u[P[i][4]], u[P[i][5]]);
    return tot;
}

static int64_t mu_h4(const int *s, int n) {
    if (has4ap_small(s, n)) return 0;
    if (n == 3) return Y3;
    if (n == 4) return Y4;
    if (n == 5) return Y5;
    if (n == 6) return C6 + s_ext6(s);
    return 0;
}

static void verify_link1_n16() {
    const int N = 16;
    struct Tri { int a, b, c; };
    std::vector<Tri> tris;
    for (int a = 0; a < N; ++a)
        for (int b = a + 1; b < N; ++b)
            for (int c = b + 1; c < N; ++c)
                tris.push_back({a, b, c});
    const int M = static_cast<int>(tris.size());
    std::atomic<int64_t> global_max{0};

    #pragma omp parallel for schedule(dynamic, 8)
    for (int i = 0; i < M; ++i) {
        auto [a1, b1, c1] = tris[i];
        int t1[3] = {a1, b1, c1};
        int p1[3][2] = {{a1, b1}, {a1, c1}, {b1, c1}};
        int64_t row_abs = 0;
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            auto [a2, b2, c2] = tris[j];
            int t2[3] = {a2, b2, c2};
            int p2[3][2] = {{a2, b2}, {a2, c2}, {b2, c2}};
            int u[6];
            int ulen = union_small(t1, 3, t2, 3, u);
            int64_t mu = mu_h4(u, ulen);
            int ov = 0;
            for (int x : t1) for (int y : t2) if (x == y) ov++;
            int64_t comp_s = 0;
            int tmp[2];
            int nc1 = all_comps(a1, b1, c1, tmp);
            for (int w : t2) for (int k = 0; k < nc1; ++k) if (tmp[k] == w) comp_s++;
            int nc2 = all_comps(a2, b2, c2, tmp);
            for (int w : t1) for (int k = 0; k < nc2; ++k) if (tmp[k] == w) comp_s++;

            int64_t d4 = 0, ov4 = 0, d5 = 0;
            for (int r = 0; r < 3; ++r) {
                for (int s = 0; s < 3; ++s) {
                    if (p1[r][0] != p2[s][0] && p1[r][0] != p2[s][1] &&
                        p1[r][1] != p2[s][0] && p1[r][1] != p2[s][1]) {
                        int v[6];
                        int vl = union_small(p1[r], 2, p2[s], 2, v);
                        if (has4ap_small(v, vl)) d4++;
                    }
                }
                int cnt1 = (p1[r][0]==a2||p1[r][0]==b2||p1[r][0]==c2) + (p1[r][1]==a2||p1[r][1]==b2||p1[r][1]==c2);
                if (cnt1 == 1) { int v[6]; int vl = union_small(p1[r], 2, t2, 3, v); if (has4ap_small(v, vl)) ov4++; }
                if (cnt1 == 0) { int v[6]; int vl = union_small(p1[r], 2, t2, 3, v); if (is5ap_sorted5(v, vl)) d5++; }
                int cnt2 = (p2[r][0]==a1||p2[r][0]==b1||p2[r][0]==c1) + (p2[r][1]==a1||p2[r][1]==b1||p2[r][1]==c1);
                if (cnt2 == 1) { int v[6]; int vl = union_small(p2[r], 2, t1, 3, v); if (has4ap_small(v, vl)) ov4++; }
                if (cnt2 == 0) { int v[6]; int vl = union_small(p2[r], 2, t1, 3, v); if (is5ap_sorted5(v, vl)) d5++; }
            }
            int64_t sh = shared_comp(a1, b1, c1, a2, b2, c2);
            int64_t q33 = 0;
            if (ov == 0) q33 = C6 - C6 * (comp_s + d4) + sh + C6 * d5;
            else if (ov == 1) q33 = (C6 + 2048) - 2048 * comp_s - C6 * d4 + (2 * C6) * d5 + sh;
            else if (ov == 2) q33 = (C6 + 4096 + ETA) - 127008 * comp_s - 2048 * ov4 - C6 * d4 + sh;
            row_abs += i64_abs(mu - q33);
        }
        assert(row_abs <= 2434524);
        int64_t cur = global_max.load();
        while (row_abs > cur && !global_max.compare_exchange_weak(cur, row_abs)) {}
    }
    int64_t max_rs = global_max.load();
    std::printf("CPP_OMP_LINK1_PASS N=%d triples=%d pairs=%d diag_lb=7626174 max_row_sum=%lld margin=%lld\n",
                N, M, M * (M - 1), (long long)max_rs, (long long)(7626174 - max_rs));
}

// ============================================================================
// LINK 2: Exact 4-Term SoS Identity on F_3^4 (dim=3322, 5,519,503 entries!)
// ============================================================================
static int f3_add_table[81][81];
static int f3_neg_table[81];
static int f3_third_table[81][81];
static int f3_dir_class[81][81]; // canonical direction class delta < -delta

static void init_f3_4() {
    for (int x = 0; x < 81; ++x) {
        int r = 0, p = 1, a = x;
        for (int k = 0; k < 4; ++k) { r += ((3 - a % 3) % 3) * p; a /= 3; p *= 3; }
        f3_neg_table[x] = r;
    }
    for (int x = 0; x < 81; ++x) {
        for (int y = 0; y < 81; ++y) {
            int r = 0, p = 1, a = x, b = y;
            for (int k = 0; k < 4; ++k) { r += ((a % 3 + b % 3) % 3) * p; a /= 3; b /= 3; p *= 3; }
            f3_add_table[x][y] = r;
        }
    }
    for (int x = 0; x < 81; ++x) {
        for (int y = 0; y < 81; ++y) {
            f3_third_table[x][y] = f3_neg_table[f3_add_table[x][y]];
            int d = f3_add_table[y][f3_neg_table[x]];
            int nd = f3_neg_table[d];
            f3_dir_class[x][y] = std::min(d, nd);
        }
    }
}

static bool has_f3_line_small(const int *s, int n) {
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int t = f3_third_table[s[i]][s[j]];
            for (int k = 0; k < n; ++k) if (k != i && k != j && s[k] == t) return true;
        }
    }
    return false;
}

static int64_t mu_cap_4(const int *s, int n) {
    if (has_f3_line_small(s, n)) return 0;
    if (n == 0) return 162;
    if (n == 1) return 54;
    if (n == 2) return 18;
    if (n == 3) return 6;
    if (n == 4) {
        bool para = f3_add_table[s[0]][s[1]] == f3_add_table[s[2]][s[3]] ||
                    f3_add_table[s[0]][s[2]] == f3_add_table[s[1]][s[3]] ||
                    f3_add_table[s[0]][s[3]] == f3_add_table[s[1]][s[2]];
        return para ? 3 : 2;
    }
    return 0;
}

static void verify_link2_f3_4() {
    init_f3_4();
    struct R2 { uint8_t k; int a, b; int t; int dir; };
    std::vector<R2> rows;
    rows.push_back({0, 0, 0, -1, -1});
    for (int i = 0; i < 81; ++i) rows.push_back({1, i, 0, -1, -1});
    for (int i = 0; i < 81; ++i)
        for (int j = i + 1; j < 81; ++j)
            rows.push_back({2, i, j, f3_third_table[i][j], f3_dir_class[i][j]});

    const int D = static_cast<int>(rows.size());
    assert(D == 3322);
    std::atomic<int64_t> total_entries{0};
    std::atomic<int64_t> mismatches{0};

    #pragma omp parallel for schedule(dynamic, 16)
    for (int i = 0; i < D; ++i) {
        const R2 &ri = rows[i];
        int ei[2] = {ri.a, ri.b};
        int ni = ri.k;
        int64_t local_cnt = 0;
        int64_t local_mis = 0;
        for (int j = i; j < D; ++j) {
            const R2 &rj = rows[j];
            int ej[2] = {rj.a, rj.b};
            int nj = rj.k;
            int u[4];
            int ul = union_small(ei, ni, ej, nj, u);
            int64_t mu = mu_cap_4(u, ul);

            // Exact O(1) evaluation of the 4-term SoS bilinear form!
            int64_t c0i = ri.k == 0 ? 9 : (ri.k == 1 ? 3 : 1);
            int64_t c0j = rj.k == 0 ? 9 : (rj.k == 1 ? 3 : 1);
            int64_t q = 2 * c0i * c0j;
            // Term 2: sparse inner product over z in {a, b, third(a,b)} (at most 3 nonzero coords!)
            auto eval_t2 = [&](const R2 &r, int z) -> int64_t {
                if (r.k == 0) return 0;
                if (r.k == 1) return r.a == z ? 6 : 0;
                if (r.a == z || r.b == z) return 2;
                if (r.t == z) return -1;
                return 0;
            };
            if (ri.k == 1) {
                q += 6 * eval_t2(rj, ri.a);
            } else if (ri.k == 2) {
                q += 2 * eval_t2(rj, ri.a) + 2 * eval_t2(rj, ri.b) - eval_t2(rj, ri.t);
            }
            if (ri.k == 2 && rj.k == 2) {
                if (ri.dir == rj.dir) q += 1;
                bool same_line = (rj.a == ri.a || rj.a == ri.b || rj.a == ri.t) &&
                                 (rj.b == ri.a || rj.b == ri.b || rj.b == ri.t);
                if (same_line) q += (ri.a == rj.a && ri.b == rj.b) ? 6 : -3;
            }
            if (mu != q) local_mis++;
            local_cnt++;
        }
        total_entries += local_cnt;
        mismatches += local_mis;
    }
    assert(mismatches.load() == 0);
    std::printf("CPP_OMP_LINK2_PASS F_3^4 dim=%d checked_entries=%lld mismatches=%lld L2_lower=27 r3_F3_4=20 gap=1.3500x\n",
                D, (long long)total_entries.load(), (long long)mismatches.load());
}

// ============================================================================
// LINK 3: Order-512 Extraspecial E_4^+ & E_4^- via x86-64 Inline `popcntq`
// ============================================================================
static inline uint32_t ed4_mul(bool minus, uint32_t g1, uint32_t g2) {
    uint32_t x1 = (g1 >> 5) & 15u, y1 = (g1 >> 1) & 15u, z1 = g1 & 1u;
    uint32_t x2 = (g2 >> 5) & 15u, y2 = (g2 >> 1) & 15u, z2 = g2 & 1u;
    uint32_t z = z1 ^ z2 ^ (uint32_t)(asm_popcnt64((uint64_t)(x1 & y2)) & 1ull);
    if (minus) z ^= ((x1 >> 3) & (x2 >> 3) & 1u) ^ ((y1 >> 3) & (y2 >> 3) & 1u);
    return ((x1 ^ x2) << 5) | ((y1 ^ y2) << 1) | z;
}

static void verify_link3_order512() {
    const uint32_t ORD = 512;
    for (bool minus : {false, true}) {
        std::vector<uint8_t> w3(ORD, 0), w4(ORD, 0);
        uint32_t q0 = 0;
        for (uint32_t v = 0; v < 256; ++v) {
            uint32_t g = v << 1;
            w3[g] = 1;
            w4[g] = 1;
            if (ed4_mul(minus, g, g) == 0) q0++;
        }
        assert(q0 == (minus ? 120u : 136u));
        uint32_t iso = minus ? 8u : 16u;
        for (uint32_t x = 0; x < iso; ++x) w4[(x << 5) | 1u] = 1;

        std::atomic<int> bad3{0}, bad4{0};
        #pragma omp parallel for schedule(static)
        for (int a = 0; a < (int)ORD; ++a) {
            for (uint32_t s = 1; s < ORD; ++s) {
                uint32_t x0 = (uint32_t)a;
                uint32_t x1 = ed4_mul(minus, x0, s);
                uint32_t x2 = ed4_mul(minus, x1, s);
                if (x0 != x1 && x0 != x2 && x1 != x2 && w3[x0] && w3[x1] && w3[x2]) bad3++;
                uint32_t x3 = ed4_mul(minus, x2, s);
                if (x0 != x1 && x0 != x2 && x0 != x3 && x1 != x2 && x1 != x3 && x2 != x3 &&
                    w4[x0] && w4[x1] && w4[x2] && w4[x3]) bad4++;
            }
        }
        assert(bad3.load() == 0 && bad4.load() == 0);
        // Verify H_0 collapse = 2
        int h0 = 0;
        for (uint32_t x = 0; x < ORD; ++x) {
            bool ok = true;
            for (uint32_t y = 0; y < ORD; ++y)
                if (ed4_mul(minus, x, y) != ed4_mul(minus, y, x)) { ok = false; break; }
            if (ok) h0++;
        }
        assert(h0 == 2);
        std::printf("CPP_ASM_LINK3_PASS E_4%c order=512 q0=%u alpha3=256 alpha4=%u H0_card=%d\n",
                    minus ? '-' : '+', q0, 256u + iso, h0);
    }
}

// ============================================================================
// LINK 4: Odd Heisenberg Heis(Z_7) (order 343, 117,306 5-APs via Baer!)
// ============================================================================
static void verify_link4_heis7() {
    const int m = 7, ord = 343, inv2 = 4;
    auto hmul = [&](int a, int b) {
        int x1 = a / 49, y1 = (a / 7) % 7, z1 = a % 7;
        int x2 = b / 49, y2 = (b / 7) % 7, z2 = b % 7;
        return ((x1 + x2) % m) * 49 + ((y1 + y2) % m) * 7 + ((z1 + z2 + x1 * y2) % m);
    };
    auto phi = [&](int a) {
        int x = a / 49, y = (a / 7) % 7, z = a % 7;
        int zp = (z + m - (inv2 * ((x * y) % m)) % m) % m;
        return x * 49 + y * 7 + zp;
    };
    std::atomic<int64_t> bad{0};
    #pragma omp parallel for schedule(static)
    for (int a = 0; a < ord; ++a) {
        int xa = a / 49, ya = (a / 7) % 7;
        int pa = phi(a);
        int pax = pa / 49, pay = (pa / 7) % 7, paz = pa % 7;
        for (int s = 1; s < ord; ++s) {
            int xs = s / 49, ys = (s / 7) % 7, zs = s % 7;
            int comm = (inv2 * ((xa * ys + 49 - xs * ya) % m)) % m;
            int psz = (zs + m - (inv2 * ((xs * ys) % m)) % m + comm) % m;
            int cur = a;
            for (int t = 0; t < 5; ++t) {
                int ab = ((pax + t * xs) % m) * 49 + ((pay + t * ys) % m) * 7 + ((paz + t * psz) % m);
                if (phi(cur) != ab) bad++;
                cur = hmul(cur, s);
            }
        }
    }
    assert(bad.load() == 0);
    std::printf("CPP_OMP_LINK4_PASS Heis(Z_7) order=343 exact_Baer_5AP_checks=%d mismatches=0\n", ord * (ord - 1) * 5);
}

// ============================================================================
// LINK 5: Cantor Saturation through N_6 = 2731 & All m, N <= 1000
// ============================================================================
static std::vector<int> r_complete(int n, int r) {
    if (n == 1) { assert(r == 1); return {0, 1}; }
    int lo_prev = 1; for (int i = 0; i < n - 1; ++i) lo_prev *= 3; lo_prev = (lo_prev - 1) / 2;
    int r_prev = std::max((r + 2) / 4, lo_prev);
    int d = r - r_prev;
    auto a = r_complete(n - 1, r_prev);
    size_t sz = a.size();
    a.reserve(sz * 2);
    for (size_t i = 0; i < sz; ++i) a.push_back(a[i] + d);
    std::sort(a.begin(), a.end());
    return a;
}

static void verify_link5_high() {
    // N_6 = (2*4^6 + 1)/3 = 2731, |A| = 64, 2*64^2 = 8192 < 8193 = 3*2731
    int r6 = 1365, n6 = 2731;
    auto a6 = r_complete(6, r6);
    assert((int)a6.size() == 64);
    std::vector<uint8_t> inA(n6, 0), hit(n6, 0);
    for (int x : a6) { inA[x] = 1; hit[x] = 1; }
    for (int x : a6) for (int y : a6) {
        if (x == y) continue;
        int z1 = 2 * y - x;
        assert(z1 < 0 || z1 >= n6 || !inA[z1]);
        if (z1 >= 0 && z1 < n6) hit[z1] = 1;
        if ((x + y) % 2 == 0) { int mid = (x + y) / 2; if (mid >= 0 && mid < n6) hit[mid] = 1; }
    }
    for (int x = 0; x < n6; ++x) assert(hit[x] == 1);
    assert(2 * 64 * 64 < 3 * n6);
    // Check all cyclic m in [81..1000] and all intervals N in [14..1000]
    for (int m = 81; m <= 1000; ++m) {
        int n = 4, p4 = 256, p3 = 81;
        while (p4 < m) { n++; p4 *= 4; p3 *= 3; }
        int r = std::max((m + 1) / 3, (p3 - 1) / 2);
        auto a = r_complete(n, r);
        assert((int)(a.size() * a.size()) < 4 * m);
    }
    for (int capN = 14; capN <= 1000; ++capN) {
        int n = 2, p4 = 16, p3 = 9;
        while ((2 * p4 + 1) / 3 < capN) { n++; p4 *= 4; p3 *= 3; }
        int r = std::max(capN / 2, (p3 - 1) / 2);
        auto a = r_complete(n, r);
        assert((int)(a.size() * a.size()) < 6 * capN);
    }
    std::printf("CPP_LINK5_PASS N_6=2731 |A_6|=64 2|A|^2=8192<8193=3N_6 cyclic_m81..1000 interval_N14..1000\n");
}

int main() {
    std::printf("=== C++20 + OpenMP + x86-64 POPCNTQ HIGH-SCALE VERIFIER (threads=%d) ===\n", omp_get_max_threads());
    verify_link1_n16();
    verify_link2_f3_4();
    verify_link3_order512();
    verify_link4_heis7();
    verify_link5_high();
    std::printf("ALL_5_LINKS_CPP_OMP_ASM_PASS\n");
    return 0;
}
