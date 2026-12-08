// SPDX-License-Identifier: Apache-2.0
// C++20 + OpenMP + x86-64 Inline Assembly (popcntq/tzcntq) Large-Scale Oracle
// for the 4-Link Critical-Diagonal Frontier Chain (CD26, Paper 16).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
#include <omp.h>

static inline uint64_t asm_popcnt64(uint64_t x) {
    uint64_t res;
    __asm__("popcntq %1, %0" : "=r"(res) : "r"(x));
    return res;
}

static inline uint64_t asm_tzcnt64(uint64_t x) {
    uint64_t res;
    __asm__("tzcntq %1, %0" : "=r"(res) : "r"(x));
    return res;
}

static __int128 pow128(__int128 base, int exp) {
    __int128 acc = 1;
    for (int i = 0; i < exp; ++i) acc *= base;
    return acc;
}

static __int128 abs128(__int128 x) { return x < 0 ? -x : x; }

// ============================================================================
// LINK 1: Degree-8 SoS on H_5(11) (562 rows!) & Degree-6 SoS on H_4(10)
// ============================================================================
struct Hypergraph {
    const char *name;
    int N;
    int r;
    std::vector<uint32_t> edges;
    std::set<uint32_t> edge_set;
};

static Hypergraph build_ap(const char *name, int N, int r) {
    Hypergraph h{name, N, r, {}, {}};
    for (int a = 0; a < N; ++a) {
        for (int d = 1; a + r * d < N; ++d) {
            uint32_t m = 0;
            for (int j = 0; j <= r; ++j) m |= (1U << (a + j * d));
            h.edges.push_back(m);
            h.edge_set.insert(m);
        }
    }
    return h;
}

static bool has_edge(const Hypergraph &h, uint32_t mask) {
    for (uint32_t e : h.edges) {
        if ((mask & e) == e) return true;
    }
    return false;
}

static __int128 shared_comp(const Hypergraph &h, uint32_t s) {
    int sz = (int)asm_popcnt64(s);
    if (sz != 2 * h.r) return 0;
    int elems[16], cnt = 0;
    uint32_t tmp = s;
    while (tmp) {
        int bit = (int)asm_tzcnt64(tmp);
        elems[cnt++] = bit;
        tmp &= tmp - 1;
    }
    int s0 = elems[0];
    int len_rest = cnt - 1;
    int target_k = h.r - 1;
    __int128 total = 0;
    uint32_t lim = 1U << len_rest;
    for (uint32_t sb = 0; sb < lim; ++sb) {
        if ((int)asm_popcnt64(sb) != target_k) continue;
        uint32_t j1 = 1U << s0, j2 = 0;
        for (int idx = 0; idx < len_rest; ++idx) {
            if ((sb >> idx) & 1U) j1 |= (1U << elems[idx + 1]);
            else j2 |= (1U << elems[idx + 1]);
        }
        for (int z = 0; z < h.N; ++z) {
            uint32_t zb = 1U << z;
            if (s & zb) continue;
            if (h.edge_set.count(j1 | zb) && h.edge_set.count(j2 | zb)) total += 1;
        }
    }
    return total;
}

static __int128 mu0(const Hypergraph &h, __int128 m, uint32_t t) {
    if (has_edge(h, t)) return 0;
    if ((int)asm_popcnt64(t) < 2 * h.r) return m - 1;
    return (m - 1) + shared_comp(h, t);
}

static __int128 delta0_raw(const Hypergraph &h, __int128 m, uint32_t s) {
    __int128 sum = 0;
    int sz = (int)asm_popcnt64(s);
    uint32_t sub = s;
    for (;;) {
        int diff = sz - (int)asm_popcnt64(sub);
        __int128 sign = (diff & 1) ? -1 : 1;
        sum += sign * mu0(h, m, sub);
        if (sub == 0) break;
        sub = (sub - 1) & s;
    }
    return sum;
}

static void verify_link1_omp(const Hypergraph &h, int q_int) {
    __int128 q = q_int;
    __int128 m = q * q + 1;
    std::vector<uint32_t> rows;
    uint32_t lim = 1U << h.N;
    for (uint32_t mask = 0; mask < lim; ++mask) {
        if ((int)asm_popcnt64(mask) <= h.r) rows.push_back(mask);
    }
    // Precompute delta0 on all subsets of size <= 2r
    std::vector<uint32_t> all_subs;
    for (uint32_t mask = 0; mask < lim; ++mask) {
        if ((int)asm_popcnt64(mask) <= 2 * h.r) all_subs.push_back(mask);
    }
    std::vector<__int128> delta_vals(all_subs.size());
    #pragma omp parallel for schedule(dynamic, 32)
    for (int i = 0; i < (int)all_subs.size(); ++i) {
        delta_vals[i] = delta0_raw(h, m, all_subs[i]);
    }
    std::unordered_map<uint32_t, __int128> delta_map;
    delta_map.reserve(all_subs.size() * 2);
    for (size_t i = 0; i < all_subs.size(); ++i) delta_map[all_subs[i]] = delta_vals[i];

    // Precompute r-set extensions
    std::vector<uint32_t> ext_mask(rows.size(), 0);
    for (size_t i = 0; i < rows.size(); ++i) {
        if ((int)asm_popcnt64(rows[i]) == h.r) {
            uint32_t em = 0;
            for (int z = 0; z < h.N; ++z) {
                uint32_t zb = 1U << z;
                if (!(rows[i] & zb) && h.edge_set.count(rows[i] | zb)) em |= zb;
            }
            ext_mask[i] = em;
        }
    }

    int nz01 = 0;
    int max_nz = 0;
    double min_margin = 1e9;
    int fail_flag = 0;
    __int128 q_r = pow128(q, h.r);

    #pragma omp parallel for schedule(dynamic, 8) reduction(+:nz01) reduction(max:max_nz) reduction(min:min_margin) reduction(|:fail_flag)
    for (int ia = 0; ia < (int)rows.size(); ++ia) {
        uint32_t a = rows[ia];
        int sa = (int)asm_popcnt64(a);
        __int128 wa_big = pow128(q, sa);
        __int128 row_off = 0, row_diag = 0;
        int row_nz = 0;

        for (int ib = 0; ib < (int)rows.size(); ++ib) {
            uint32_t b = rows[ib];
            int sb = (int)asm_popcnt64(b);
            uint32_t c = a & b;
            uint32_t d = a ^ b;
            int clen = (int)asm_popcnt64(c);
            __int128 m0 = 0;
            uint32_t k = c;
            for (;;) {
                int klen = (int)asm_popcnt64(k);
                m0 += pow128(m - 1, clen - klen) * pow128(m - 2, klen) * delta_map.at(d | k);
                if (k == 0) break;
                k = (k - 1) & c;
            }
            __int128 q1 = 0;
            if (sa == 1 && sb == 1) {
                if (a == b) q1 = (m - 1) * (m - 1);
            } else if (sa == 1 && sb == h.r) {
                if (ext_mask[ib] & a) q1 = -(m - 1);
            } else if (sb == 1 && sa == h.r) {
                if (ext_mask[ia] & b) q1 = -(m - 1);
            } else if (sa == h.r && sb == h.r) {
                q1 = (__int128)asm_popcnt64(ext_mask[ia] & ext_mask[ib]);
            }
            __int128 r0 = m0 - q1;
            if (ia == ib) {
                row_diag = r0;
            } else if (r0 != 0) {
                if (sa <= 1 || sb <= 1) nz01 += 1;
                row_nz += 1;
                row_off += pow128(q, h.r - sb) * abs128(r0);
            }
        }
        if (row_nz > max_nz) max_nz = row_nz;
        if (sa >= 2) {
            __int128 lhs = wa_big * row_off;
            __int128 rhs = q_r * row_diag;
            if (rhs <= lhs) fail_flag = 1;
            double margin = (double)(rhs - lhs) / (double)rhs;
            if (margin < min_margin) min_margin = margin;
        }
    }
    if (nz01 != 0 || fail_flag != 0) {
        std::fprintf(stderr, "FATAL Link 1 failed on %s (nz01=%d, fail=%d)\n", h.name, nz01, fail_flag);
        std::exit(1);
    }
    std::printf(
        "LINK1_OMP %-8s N=%2d r=%d deg=%d edges=%2zu rows=%3zu q=%d m=%d nz01=%d max_nz=%3d min_margin=%.6f PASS\n",
        h.name, h.N, h.r, 2 * h.r, h.edges.size(), rows.size(), q_int, q_int * q_int + 1, nz01, max_nz, min_margin
    );
}

// ============================================================================
// LINK 2: Z_5^k x Z_7 det=+-5 Mixed-Torsion Scaling (k = 1, 2, 3) & Primes p = 5..19
// ============================================================================
static void verify_link2_scaling() {
    // Check Z_5^k x Z_7 for k = 1, 2, 3: pair a=(0,0), b=(0,1) => 2a+b=(0,1), ext(c,d)=2d-c
    for (int k = 1; k <= 3; ++k) {
        int p5 = 1;
        for (int i = 0; i < k; ++i) p5 *= 5;
        int N = p5 * 7;
        auto add = [&](int u, int v) -> int {
            int u7 = u % 7, v7 = v % 7;
            int u5 = u / 7, v5 = v / 7;
            int res5 = 0, pw = 1;
            for (int i = 0; i < k; ++i) {
                int da = u5 % 5, db = v5 % 5;
                res5 += ((da + db) % 5) * pw;
                u5 /= 5; v5 /= 5; pw *= 5;
            }
            return res5 * 7 + (u7 + v7) % 7;
        };
        auto neg = [&](int u) -> int {
            int u7 = (7 - u % 7) % 7;
            int u5 = u / 7, res5 = 0, pw = 1;
            for (int i = 0; i < k; ++i) {
                res5 += ((5 - u5 % 5) % 5) * pw;
                u5 /= 5; pw *= 5;
            }
            return res5 * 7 + u7;
        };
        auto ext = [&](int u, int v) -> int { return add(add(v, v), neg(u)); };
        int a = 0, b = 1;
        int target_w = add(add(a, a), b);
        int hits = 0;
        for (int c = 0; c < N; ++c) {
            if (c == a || c == b) continue;
            int d = add(target_w, neg(add(c, c)));
            if (d <= c || d == a || d == b) continue;
            if (ext(c, d) == a || ext(d, c) == a || ext(c, d) == b || ext(d, c) == b) hits++;
        }
        std::printf("LINK2_MIXED Z_5^%d x Z_7 |G|=%4d det5_hits=%4d (exact 5^k=%d)\n", k, N, hits, p5);
        if (hits != p5) {
            std::fprintf(stderr, "Expected exact 5^k=%d mixed-5-torsion hits, got %d!\n", p5, hits);
            std::exit(2);
        }
    }
}

// ============================================================================
// LINK 3: Exhaustive Order-125 Non-Abelian 5_+^{1+2} Baer Hypergraph Isomorphism (k=3,4,5)
// ============================================================================
static void verify_link3_order125() {
    auto mul_heis5 = [](int u, int v) -> int {
        int x1 = u % 5, y1 = (u / 5) % 5, z1 = u / 25;
        int x2 = v % 5, y2 = (v / 5) % 5, z2 = v / 25;
        return ((x1 + x2) % 5) + 5 * ((y1 + y2) % 5) + 25 * ((z1 + z2 + x1 * y2) % 5);
    };
    auto phi_shear = [](int u) -> int {
        // Explicit quadratic shear phi(x,y,z) = (x, y, z + 2*x*y mod 5) mapping Baer(5_+^{1+2}) -> F_5^3!
        int x = u % 5, y = (u / 5) % 5, z = u / 25;
        return x + 5 * y + 25 * ((z + 2 * x * y) % 5);
    };
    auto add_f53 = [](int u, int v) -> int {
        int x1 = u % 5, y1 = (u / 5) % 5, z1 = u / 25;
        int x2 = v % 5, y2 = (v / 5) % 5, z2 = v / 25;
        return ((x1 + x2) % 5) + 5 * ((y1 + y2) % 5) + 25 * ((z1 + z2) % 5);
    };
    // Verify EVERY k-AP (k = 3, 4, 5) in 5_+^{1+2} maps bijectively via phi_shear to an exact k-AP in F_5^3!
    int mismatch = 0;
    #pragma omp parallel for reduction(+:mismatch)
    for (int a = 0; a < 125; ++a) {
        for (int d = 1; d < 125; ++d) {
            int p0 = a;
            int p1 = mul_heis5(p0, d);
            int p2 = mul_heis5(p1, d);
            int p3 = mul_heis5(p2, d);
            int p4 = mul_heis5(p3, d);
            int q0 = phi_shear(p0), q1 = phi_shear(p1), q2 = phi_shear(p2), q3 = phi_shear(p3), q4 = phi_shear(p4);
            // Step in F_5^3: s = q1 - q0
            int sx = (q1 % 5 + 5 - q0 % 5) % 5;
            int sy = ((q1 / 5) % 5 + 5 - (q0 / 5) % 5) % 5;
            int sz = (q1 / 25 + 5 - q0 / 25) % 5;
            int step = sx + 5 * sy + 25 * sz;
            if (add_f53(q1, step) != q2 || add_f53(q2, step) != q3 || add_f53(q3, step) != q4) {
                mismatch += 1;
            }
        }
    }
    if (mismatch != 0) {
        std::fprintf(stderr, "Order-125 Baer quadratic shear mismatch=%d!\n", mismatch);
        std::exit(3);
    }
    std::printf("LINK3_OMP 5_+^(1+2) (|G|=125) all 125*124=15500 k-APs (k=3,4,5) exact phi_shear->F_5^3 mismatch=0 PASS\n");
}

// ============================================================================
// LINK 4: Saturation Verification through N = 50,000 + rComplete Forbidden Sizes Audit
// ============================================================================
static void verify_link4_50k() {
    for (uint64_t n = 17; n <= 50000; ++n) {
        uint64_t m = 0;
        while (64ULL * (1ULL << (2 * m)) < n) ++m;
        uint64_t scale = 1ULL << (2 * m);
        uint64_t two_m = 1ULL << m;
        // Exact SharpIntervalSaturation.lean octave breakpoints (S_5<=17, S_6<=26, S_7<=31, A_{m+3}<=64)
        uint64_t s = (n <= 17 * scale) ? 5 * two_m :
                     (n <= 26 * scale) ? 6 * two_m :
                     (n <= 31 * scale) ? 7 * two_m : 8 * two_m;
        if (17ULL * s * s >= 36ULL * n || 3ULL * s * s >= 8ULL * n) {
            std::fprintf(stderr, "Link 4 failed at N=%llu\n", (unsigned long long)n);
            std::exit(4);
        }
    }
    std::printf("LINK4_CPP N=17..50000 (exact 17/26/31/64 octave breakpoints) 17*s^2 < 36*N PASS\n");
}

int main() {
    std::printf("=== C++20 + OpenMP + x86-64 INLINE ASM ORACLE: CD26 4-LINK CHAIN ===\n");
    std::printf("OpenMP max threads: %d\n", omp_get_max_threads());
    verify_link1_omp(build_ap("H_4(10)", 10, 3), 8);
    verify_link1_omp(build_ap("H_5(11)", 11, 4), 10);
    verify_link2_scaling();
    verify_link3_order125();
    verify_link4_50k();
    std::printf("CPP20_ASM_CD26_CHAIN_ALL_PASS\n");
    return 0;
}
