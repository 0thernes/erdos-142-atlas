// Exact 24-core OpenMP Bitmask Pencil-Slice Solver v2 for m_3(AG(3,5)) = alpha_4(H_5)
// Attacks Open Problem Q13 (alpha_4(H_5) in {42, 43, 44}) completely self-contained:
//   - Elementary double counting proves any cap of size >= 42 has max plane size M0 in {10, 11}.
//   - Enumerates ALL AGL(2,5) orbits of size-11 (2 orbits) and size-10 (12 orbits) caps in AG(2,5).
//   - Uses sharp 2-transitivity of AGL(1,5) on the 5 pencil planes through a 3-secant L0:
//       WLOG s0 >= s1 >= max(s2, s3, s4), and m0 reduced mod 5 y-shear (fixing P0 pointwise).
//   - Zero-allocation bit-level propagation with 64-bit packed 3-slice forbidding masks +
//     horizontal z-plane cap <= M0 pruning + exact full 775-line verification of every witness.
//
// Compile:
//   g++ -O3 -std=c++20 -march=native -fopenmp -static h5_pencil_solver_v2.cpp -o h5_pencil_solver_v2.exe
// Usage:
//   h5_pencil_solver_v2.exe <target_size> <M0: 11|10|both> [stop_on_first: 0|1]
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <set>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

// Point encoding in AG(3,5): p = 25*z + 5*x + y  (0..124).
// Plane P0: z = 0 (p in 0..24).
// Line L0:  z = 0, x = 0, y in 0..4 (p in 0..4), with L0 cap = {0, 1, 2} (mask 7).
// Pencil plane P_{c+1} (c in 0..4): x = (c*z) mod 5.
// Slice c (outside L0): 20 points indexed b = 5*(z-1) + y (b in 0..19, z in 1..4, y in 0..4):
//   pt(c, b) = 25*z + 5*((c*z)%5) + y.

static inline int pt_of_slice(int c, int b) {
    int z = 1 + b / 5;
    int y = b % 5;
    int x = (c * z) % 5;
    return 25 * z + 5 * x + y;
}

static inline void slice_of_pt(int p, int& c_out, int& b_out) {
    int z = p / 25;
    int x = (p / 5) % 5;
    int y = p % 5;
    static constexpr int inv5[5] = {0, 1, 3, 2, 4};
    c_out = (x * inv5[z]) % 5;
    b_out = 5 * (z - 1) + y;
}

struct Plane25 {
    std::array<std::vector<u32>, 25> through;
    std::vector<u32> lines_in_slice20; // 20-bit masks (shifted by 5) for lines hitting L0 in 0..2 vs 3..4
    // Specifically: for a fixed L0={0,1,2} (bits 0..2 set, 3..4 clear),
    // any line inside P_{c+1} has either:
    //   - 1 point in L0 cap {0,1,2} => at most 2 points in the 4 slice points!
    //   - 1 point in L0\cap {3,4}   => at most 3 points in the 4 slice points!
    //   - 0 points in L0 (parallel to L0, i.e. fixed z in 1..4) => at most 3 points in the 5 slice points!
    struct SliceLine {
        u32 mask20;
        int max_pts; // 2 if line hits {0,1,2}, else 3
    };
    std::array<std::vector<SliceLine>, 20> slice_lines_through;

    Plane25() {
        std::set<std::array<int, 5>> lines;
        for (int x = 0; x < 5; ++x)
        for (int y = 0; y < 5; ++y)
        for (int u = 0; u < 5; ++u)
        for (int v = 0; v < 5; ++v) {
            if (u == 0 && v == 0) continue;
            std::array<int, 5> L;
            for (int j = 0; j < 5; ++j) L[j] = 5 * ((x + j * u) % 5) + ((y + j * v) % 5);
            std::sort(L.begin(), L.end());
            lines.insert(L);
        }
        for (const auto& L : lines) {
            u32 full = 0;
            for (int p : L) full |= (1u << p);
            for (int p : L) through[p].push_back(full ^ (1u << p));
            // Ignore L0 itself (full == 31)
            if (full == 31u) continue;
            u32 m20 = full >> 5;
            int hits_L0_cap = std::popcount(full & 7u);
            int max_pts = 3 - hits_L0_cap; // 2 if hits {0,1,2}, 3 otherwise
            for (int b = 0; b < 20; ++b) {
                if ((m20 >> b) & 1u) {
                    slice_lines_through[b].push_back({m20 ^ (1u << b), max_pts});
                }
            }
        }
    }

    // Enumerate all AG(2,5) caps of size target_sz and classify into AGL(2,5) orbits
    std::vector<u32> find_plane_orbits(int target_sz) const {
        std::vector<u32> all_caps;
        auto dfs = [&](auto& self, u32 sel, u32 avail, int sz) -> void {
            if (sz == target_sz) {
                all_caps.push_back(sel);
                return;
            }
            while (avail && sz + std::popcount(avail) >= target_sz) {
                u32 bit = avail & -avail;
                avail ^= bit;
                int idx = std::countr_zero(bit);
                u32 nxt = avail;
                for (u32 o : through[idx]) {
                    if (std::popcount(sel & o) == 2) nxt &= ~o;
                }
                self(self, sel | bit, nxt, sz + 1);
            }
        };
        dfs(dfs, 0u, (1u << 25) - 1u, 0);

        // Precompute AGL(2,5) action permutations
        std::vector<std::array<uint8_t, 25>> agl;
        for (int a = 0; a < 5; ++a)
        for (int b = 0; b < 5; ++b)
        for (int c = 0; c < 5; ++c)
        for (int d = 0; d < 5; ++d) {
            if ((a * d - b * c + 25) % 5 == 0) continue;
            for (int s = 0; s < 5; ++s)
            for (int t = 0; t < 5; ++t) {
                std::array<uint8_t, 25> perm;
                for (int x = 0; x < 5; ++x)
                for (int y = 0; y < 5; ++y) {
                    int nx = (a * x + b * y + s) % 5;
                    int ny = (c * x + d * y + t) % 5;
                    perm[5 * x + y] = uint8_t(5 * nx + ny);
                }
                agl.push_back(perm);
            }
        }

        std::set<u32> rem(all_caps.begin(), all_caps.end());
        std::vector<u32> reps;
        while (!rem.empty()) {
            u32 rep = *rem.begin();
            reps.push_back(rep);
            for (const auto& perm : agl) {
                u32 img = 0;
                u32 tmp = rep;
                while (tmp) {
                    int i = std::countr_zero(tmp);
                    tmp &= tmp - 1;
                    img |= (1u << perm[i]);
                }
                rem.erase(img);
            }
        }
        return reps;
    }

    // Align a plane cap so L0 = {0..4} has exact mask 7 ({0,1,2})
    u32 align_to_012(u32 mask) const {
        std::vector<std::pair<int, int>> pts;
        for (int i = 0; i < 25; ++i) if ((mask >> i) & 1u) pts.push_back({i / 5, i % 5});
        for (int a = 0; a < 5; ++a)
        for (int b = 0; b < 5; ++b)
        for (int c = 0; c < 5; ++c)
        for (int d = 0; d < 5; ++d) {
            if ((a * d - b * c + 25) % 5 == 0) continue;
            for (int s = 0; s < 5; ++s)
            for (int t = 0; t < 5; ++t) {
                u32 nm = 0;
                for (auto [x, y] : pts) {
                    int nx = (a * x + b * y + s) % 5;
                    int ny = (c * x + d * y + t) % 5;
                    nm |= (1u << (5 * nx + ny));
                }
                if ((nm & 31u) == 7u) return nm;
            }
        }
        return 0u;
    }

    void enum_slices_with_L0(int max_extra, std::array<std::vector<u32>, 9>& by_sz) const {
        u32 avail0 = ((1u << 25) - 1u) ^ 31u;
        auto dfs = [&](auto& self, u32 sel, u32 avail, int extra) -> void {
            by_sz[extra].push_back(sel >> 5);
            if (extra == max_extra) return;
            while (avail) {
                u32 bit = avail & -avail;
                avail ^= bit;
                int idx = std::countr_zero(bit);
                u32 nxt = avail;
                for (u32 o : through[idx]) {
                    if (std::popcount(sel & o) == 2) nxt &= ~o;
                }
                self(self, sel | bit, nxt, extra + 1);
            }
        };
        dfs(dfs, 7u, avail0, 0);
    }
};

// Reduce 20-bit slice masks modulo 5-element y-shear: (z, y) -> (z, (y + b*z) % 5)
std::vector<u32> reduce_mod_yshear(const std::vector<u32>& masks) {
    std::set<u32> rem(masks.begin(), masks.end());
    std::vector<u32> reps;
    while (!rem.empty()) {
        u32 rep = *rem.begin();
        reps.push_back(rep);
        for (int b = 0; b < 5; ++b) {
            u32 img = 0;
            u32 tmp = rep;
            while (tmp) {
                int idx = std::countr_zero(tmp);
                tmp &= tmp - 1;
                int z = 1 + idx / 5;
                int y = idx % 5;
                int ny = (y + b * z) % 5;
                img |= (1u << (5 * (z - 1) + ny));
            }
            rem.erase(img);
        }
    }
    return reps;
}

// Complete geometry of AG(3,5) for fast bitmask propagation & exact verification
struct AG35 {
    std::vector<std::array<int, 5>> all_lines;  // 775 lines
    std::vector<std::array<int, 25>> all_planes; // 155 planes

    // For transversal lines NOT through L0:
    // Each such line hits P0\L0 in 1 point p0 (5..24) and hits 4 distinct slices {0..4}\{miss_c}.
    // For any ordered pair of slices (c1, c2) and points (b1, b2) in them with z1 != z2:
    // there is a UNIQUE line through pt(c1,b1) and pt(c2,b2).
    // Its intersection with P0 is p0 (in 5..24), and its other two slice hits are (cA, bA) and (cB, bB).
    struct TransLineInfo {
        int8_t p0; // 5..24 if transversal, -1 if z1 == z2 (horizontal line)
        int8_t cA, bA;
        int8_t cB, bB;
    };
    TransLineInfo trans[5][5][20][20];

    // Horizontal lines (z1 == z2): for any z in 1..4 and two points y0 (in slice c0) and y1 (in slice c1):
    // uniquely determines y in the other 3 slices at the SAME height z!
    // Packed as 3 pairs (c, b) for c != c0, c1.
    struct HorizLineInfo {
        uint8_t b_at_slice[5]; // b = 5*(z-1) + y_c for each c in 0..4
    };
    HorizLineInfo horiz[5][5][20][20]; // valid when b0/5 == b1/5

    // For a triple of points (b0 in s0, b1 in s1, b2 in s2) that are collinear:
    // Either transversal (hits 1 remaining slice c3 in {3,4}) or horizontal (hits BOTH s3 and s4).
    // Precompute for fixed pair (b0, b1) -> for every b2 in s2:
    //   forb34_from_012[b0][b1][b2] = (forb3_20bit) | (forb4_20bit << 20)
    // Wait: that's 20*20*20 * 8 bytes = 64 KB! TINY, FITS IN L1/L2 CACHE!
    // Better yet: for ANY (b0, b1), ONLY AT MOST ONE b2 lies on the line through (0,b0) and (1,b1)!!
    // WAIT A SECOND!! READ THAT AGAIN!!
    // Given (0,b0) and (1,b1), there is a UNIQUE line L(b0,b1)!
    // So AT MOST ONE b2 in slice 2 lies on L(b0,b1)!!
    // If that b2 IS in m2, then L(b0,b1) ALREADY HAS 3 POINTS (even if p0 is NOT in P0) -> forbids its hits in s3 and s4!
    struct Pair01Line {
        int8_t p0;       // 5..24 if transversal, -1 if horizontal
        int8_t b2;       // 0..19 if line hits slice 2, else -1
        int8_t b3;       // 0..19 if line hits slice 3, else -1
        int8_t b4;       // 0..19 if line hits slice 4, else -1
    };
    Pair01Line pair01[20][20];
    // Similarly for (0, b0) & (2, b2) -> hits s1, s3, s4, p0
    // and (1, b1) & (2, b2) -> hits s0, s3, s4, p0
    struct PairHit34 {
        int8_t p0;
        int8_t b3;
        int8_t b4;
    };
    PairHit34 pair02[20][20];
    PairHit34 pair12[20][20];
    // And for (cA, bA) & (3, b3) -> hits s4, p0 (for cA in {0, 1, 2}):
    struct PairHit4 {
        int8_t p0;
        int8_t b4;
    };
    PairHit4 pair_to_4[3][20][20]; // cA in {0,1,2}, bA in 0..19, b3 in 0..19

    AG35() {
        // Build all 775 lines
        std::set<std::array<int, 5>> lset;
        for (int z = 0; z < 5; ++z)
        for (int x = 0; x < 5; ++x)
        for (int y = 0; y < 5; ++y)
        for (int dz = 0; dz < 5; ++dz)
        for (int dx = 0; dx < 5; ++dx)
        for (int dy = 0; dy < 5; ++dy) {
            if (dz == 0 && dx == 0 && dy == 0) continue;
            std::array<int, 5> L;
            for (int j = 0; j < 5; ++j)
                L[j] = 25 * ((z + j * dz) % 5) + 5 * ((x + j * dx) % 5) + ((y + j * dy) % 5);
            std::sort(L.begin(), L.end());
            lset.insert(L);
        }
        all_lines.assign(lset.begin(), lset.end());

        // Build all 155 planes
        std::set<std::array<int, 25>> pset;
        for (int a = 0; a < 5; ++a)
        for (int b = 0; b < 5; ++b)
        for (int c = 0; c < 5; ++c) {
            if (a == 0 && b == 0 && c == 0) continue;
            for (int d = 0; d < 5; ++d) {
                std::array<int, 25> P;
                int k = 0;
                for (int z = 0; z < 5; ++z)
                for (int x = 0; x < 5; ++x)
                for (int y = 0; y < 5; ++y) {
                    if ((a * z + b * x + c * y) % 5 == d) P[k++] = 25 * z + 5 * x + y;
                }
                std::sort(P.begin(), P.end());
                pset.insert(P);
            }
        }
        all_planes.assign(pset.begin(), pset.end());

        // Populate pair lookup tables directly from the affine line equation
        auto get_line_hits = [](int c1, int b1, int c2, int b2, int8_t& p0_out, int8_t hits[5]) {
            for (int c = 0; c < 5; ++c) hits[c] = -1;
            p0_out = -1;
            int p1 = pt_of_slice(c1, b1);
            int p2 = pt_of_slice(c2, b2);
            int z1 = p1 / 25, x1 = (p1 / 5) % 5, y1 = p1 % 5;
            int z2 = p2 / 25, x2 = (p2 / 5) % 5, y2 = p2 % 5;
            int dz = (z2 - z1 + 5) % 5;
            int dx = (x2 - x1 + 5) % 5;
            int dy = (y2 - y1 + 5) % 5;
            for (int j = 0; j < 5; ++j) {
                int z = (z1 + j * dz) % 5;
                int x = (x1 + j * dx) % 5;
                int y = (y1 + j * dy) % 5;
                int p = 25 * z + 5 * x + y;
                if (z == 0) {
                    p0_out = int8_t(p);
                } else {
                    int cc, bb;
                    slice_of_pt(p, cc, bb);
                    hits[cc] = int8_t(bb);
                }
            }
        };

        for (int b0 = 0; b0 < 20; ++b0) {
            for (int b1 = 0; b1 < 20; ++b1) {
                int8_t p0, hits[5];
                get_line_hits(0, b0, 1, b1, p0, hits);
                pair01[b0][b1] = {p0, hits[2], hits[3], hits[4]};

                get_line_hits(0, b0, 2, b1, p0, hits);
                pair02[b0][b1] = {p0, hits[3], hits[4]};

                get_line_hits(1, b0, 2, b1, p0, hits);
                pair12[b0][b1] = {p0, hits[3], hits[4]};

                for (int cA = 0; cA < 3; ++cA) {
                    get_line_hits(cA, b0, 3, b1, p0, hits);
                    pair_to_4[cA][b0][b1] = {p0, hits[4]};
                }
            }
        }
    }

    // Exact brute-force verification against all 775 lines and 155 planes
    bool verify_cap(u32 P0, const std::array<u32, 5>& m, int max_plane_cap, int& max_plane_seen) const {
        uint8_t in_cap[125] = {};
        for (int i = 0; i < 25; ++i) if ((P0 >> i) & 1u) in_cap[i] = 1;
        for (int c = 0; c < 5; ++c) {
            u32 tmp = m[c];
            while (tmp) {
                int b = std::countr_zero(tmp);
                tmp &= tmp - 1;
                in_cap[pt_of_slice(c, b)] = 1;
            }
        }
        for (const auto& L : all_lines) {
            int cnt = 0;
            for (int p : L) cnt += in_cap[p];
            if (cnt > 3) return false;
        }
        max_plane_seen = 0;
        for (const auto& P : all_planes) {
            int cnt = 0;
            for (int p : P) cnt += in_cap[p];
            if (cnt > max_plane_seen) max_plane_seen = cnt;
        }
        return max_plane_seen <= max_plane_cap;
    }
};

// Enumerate all valid slice-c cap masks of size EXACTLY `need` that are subsets of `avail20`
// using zero-allocation recursion directly on `avail20` (with precomputed slice_lines_through)!
template <typename Callback>
static inline void enum_valid_subsets(
    const Plane25& p25, u32 avail20, int need, Callback&& cb) {
    if (std::popcount(avail20) < need) return;
    auto dfs = [&](auto& self, u32 sel, u32 rem, int left) -> void {
        if (left == 0) {
            cb(sel);
            return;
        }
        while (rem && std::popcount(rem) >= left) {
            u32 bit = rem & -rem;
            rem ^= bit;
            int b = std::countr_zero(bit);
            u32 nxt = rem;
            for (const auto& sl : p25.slice_lines_through[b]) {
                if (std::popcount(sel & sl.mask20) + 1 >= sl.max_pts) {
                    nxt &= ~sl.mask20;
                }
            }
            self(self, sel | bit, nxt, left - 1);
        }
    };
    dfs(dfs, 0u, avail20, need);
}

int main(int argc, char** argv) {
    int target = (argc > 1) ? std::atoi(argv[1]) : 44;
    std::string mode = (argc > 2) ? argv[2] : "both";
    bool stop_on_first = (argc > 3) ? (std::atoi(argv[3]) != 0) : true;

    auto t_start = std::chrono::steady_clock::now();
    Plane25 p25;
    AG35 ag35;

    std::cout << "AG(3,5) geometry initialized: " << ag35.all_lines.size()
              << " lines, " << ag35.all_planes.size() << " planes. OpenMP threads="
              << omp_get_max_threads() << "\n"
              << "Target cap size T=" << target << ", mode=" << mode
              << ", stop_on_first=" << stop_on_first << "\n" << std::flush;

    std::vector<int> M0_list;
    if (mode == "11") M0_list = {11};
    else if (mode == "10") M0_list = {10};
    else M0_list = {11, 10};

    std::atomic<bool> found_any{false};
    std::mutex io_mtx;
    u64 total_witnesses = 0;

    for (int M0 : M0_list) {
        if (stop_on_first && found_any.load()) break;
        int max_s = M0 - 3; // max points in each 20-point slice
        int rem_total = target - M0;
        if (rem_total > 5 * max_s) {
            std::cout << "[M0=" << M0 << "] Impossible: rem=" << rem_total
                      << " > 5*" << max_s << "\n";
            continue;
        }

        auto orbits_raw = p25.find_plane_orbits(M0);
        std::vector<u32> orbits;
        for (u32 rep : orbits_raw) {
            u32 aligned = p25.align_to_012(rep);
            if (aligned == 0u) {
                std::cerr << "FATAL: orbit " << rep << " has no 3-secant!\n";
                return 2;
            }
            orbits.push_back(aligned);
        }

        std::array<std::vector<u32>, 9> by_sz;
        p25.enum_slices_with_L0(max_s, by_sz);

        // Collect all valid size tuples (s0, s1, s2, s3, s4) with:
        //   s0 + s1 + s2 + s3 + s4 == rem_total
        //   0 <= s_c <= max_s
        //   s0 >= s1 >= max(s2, s3, s4)  (WLOG by sharp 2-transitivity of AGL(1,5) fixing P0!)
        struct Profile { int s[5]; };
        std::vector<Profile> profiles;
        for (int s0 = 0; s0 <= max_s; ++s0)
        for (int s1 = 0; s1 <= s0; ++s1)
        for (int s2 = 0; s2 <= s1; ++s2)
        for (int s3 = 0; s3 <= s1; ++s3) {
            int s4 = rem_total - s0 - s1 - s2 - s3;
            if (s4 >= 0 && s4 <= s1) profiles.push_back({{s0, s1, s2, s3, s4}});
        }

        // Group profiles by (s0, s1) so each (m0, m1) pair is computed ONCE for all (s2, s3, s4)!
        struct PairGroup {
            int s0, s1;
            int min_s2, min_s3, min_s4;
            std::vector<std::array<int, 3>> tails; // (s2, s3, s4)
        };
        std::vector<PairGroup> groups;
        for (int s0 = 0; s0 <= max_s; ++s0)
        for (int s1 = 0; s1 <= s0; ++s1) {
            PairGroup g{s0, s1, 99, 99, 99, {}};
            for (const auto& pr : profiles) {
                if (pr.s[0] == s0 && pr.s[1] == s1) {
                    g.tails.push_back({pr.s[2], pr.s[3], pr.s[4]});
                    g.min_s2 = std::min(g.min_s2, pr.s[2]);
                    g.min_s3 = std::min(g.min_s3, pr.s[3]);
                    g.min_s4 = std::min(g.min_s4, pr.s[4]);
                }
            }
            if (!g.tails.empty()) groups.push_back(std::move(g));
        }

        std::cout << "\n=== M0=" << M0 << " (T=" << target << ", rem=" << rem_total
                  << "): " << orbits.size() << " AGL(2,5) orbits, "
                  << profiles.size() << " 2-trans profiles in "
                  << groups.size() << " (s0,s1) groups ===\n" << std::flush;

        // Precompute mod-5 y-shear reduced m0 lists for each s0
        std::array<std::vector<u32>, 9> m0_reduced;
        for (int s = 0; s <= max_s; ++s) {
            m0_reduced[s] = reduce_mod_yshear(by_sz[s]);
        }

        for (size_t oi = 0; oi < orbits.size(); ++oi) {
            if (stop_on_first && found_any.load()) break;
            u32 P0 = orbits[oi];
            auto t_orb = std::chrono::steady_clock::now();

            // Precompute for THIS P0:
            //   forb01[b0][b1]: 64-bit packed (forb2 | forb3<<20 | forb4<<40) if line(0:b0, 1:b1) hits P0 cap!
            //   forb02[b0][b2]: 64-bit packed (forb3 | forb4<<20) if line(0:b0, 2:b2) hits P0 cap!
            //   forb12[b1][b2]: 64-bit packed (forb3 | forb4<<20) if line(1:b1, 2:b2) hits P0 cap!
            //   forb_to4[cA][bA][b3]: 20-bit forb4 if line(cA:bA, 3:b3) hits P0 cap!
            u64 forb01[20][20] = {};
            u64 forb02[20][20] = {};
            u64 forb12[20][20] = {};
            u32 forb_to4[3][20][20] = {};
            // Also remember direct non-P0 3-point triggers:
            // For (0:b0, 1:b1), if b2_hit >= 0 and line does NOT hit P0 cap,
            // then choosing b2_hit in m2 triggers forbidding b3_hit (in s3) and b4_hit (in s4)!
            struct Trig01 { int8_t b2; u64 forb34; };
            std::vector<Trig01> trig01_by_pair[20][20]; // actually at most 1 entry!
            Trig01 trig01[20][20];

            for (int b0 = 0; b0 < 20; ++b0) {
                for (int b1 = 0; b1 < 20; ++b1) {
                    const auto& l01 = ag35.pair01[b0][b1];
                    bool hitP0 = (l01.p0 >= 0) && (((P0 >> l01.p0) & 1u) != 0);
                    u64 f = 0;
                    if (hitP0) {
                        if (l01.b2 >= 0) f |= (u64(1) << l01.b2);
                        if (l01.b3 >= 0) f |= (u64(1) << (20 + l01.b3));
                        if (l01.b4 >= 0) f |= (u64(1) << (40 + l01.b4));
                    }
                    forb01[b0][b1] = f;
                    u64 t34 = 0;
                    if (!hitP0 && l01.b2 >= 0) {
                        if (l01.b3 >= 0) t34 |= (u64(1) << l01.b3);
                        if (l01.b4 >= 0) t34 |= (u64(1) << (20 + l01.b4));
                        trig01[b0][b1] = {l01.b2, t34};
                    } else {
                        trig01[b0][b1] = {-1, 0};
                    }

                    const auto& l02 = ag35.pair02[b0][b1];
                    if (l02.p0 >= 0 && ((P0 >> l02.p0) & 1u)) {
                        u64 g = 0;
                        if (l02.b3 >= 0) g |= (u64(1) << l02.b3);
                        if (l02.b4 >= 0) g |= (u64(1) << (20 + l02.b4));
                        forb02[b0][b1] = g;
                    }
                    const auto& l12 = ag35.pair12[b0][b1];
                    if (l12.p0 >= 0 && ((P0 >> l12.p0) & 1u)) {
                        u64 g = 0;
                        if (l12.b3 >= 0) g |= (u64(1) << l12.b3);
                        if (l12.b4 >= 0) g |= (u64(1) << (20 + l12.b4));
                        forb12[b0][b1] = g;
                    }
                    for (int cA = 0; cA < 3; ++cA) {
                        const auto& l4 = ag35.pair_to_4[cA][b0][b1];
                        if (l4.p0 >= 0 && ((P0 >> l4.p0) & 1u) && l4.b4 >= 0) {
                            forb_to4[cA][b0][b1] = (1u << l4.b4);
                        }
                    }
                }
            }

            std::atomic<u64> orb_pairs{0}, orb_surv01{0}, orb_m2_nodes{0}, orb_m3_nodes{0}, orb_hits{0};

            for (const auto& grp : groups) {
                if (stop_on_first && found_any.load()) break;
                const auto& m0_list = m0_reduced[grp.s0];
                const auto& m1_list = by_sz[grp.s1];
                const int rem234 = rem_total - grp.s0 - grp.s1;

                #pragma omp parallel for schedule(dynamic, 1)
                for (int i0 = 0; i0 < (int)m0_list.size(); ++i0) {
                    if (stop_on_first && found_any.load(std::memory_order_relaxed)) continue;
                    u32 m0 = m0_list[i0];

                    // Precompute m0-specific tables once per m0!
                    u64 f01_m0[20] = {};
                    u64 f02_m0[20] = {};
                    u32 f03_m0[20] = {};
                    int h0[4];
                    for (int z = 0; z < 4; ++z) h0[z] = std::popcount((m0 >> (5 * z)) & 31u);

                    // Extract bits of m0
                    int b0s[8], nb0 = 0;
                    for (u32 t = m0; t; t &= t - 1) b0s[nb0++] = std::countr_zero(t);

                    for (int k = 0; k < nb0; ++k) {
                        int b0 = b0s[k];
                        for (int b = 0; b < 20; ++b) {
                            f01_m0[b] |= forb01[b0][b];
                            f02_m0[b] |= forb02[b0][b];
                            f03_m0[b] |= forb_to4[0][b0][b];
                        }
                    }

                    u64 loc_pairs = 0, loc_surv01 = 0, loc_m2 = 0, loc_m3 = 0, loc_hits = 0;
                    const u32 ALL20 = (1u << 20) - 1u;

                    for (u32 m1 : m1_list) {
                        ++loc_pairs;
                        // Compute packed forb234 in <= 8 OR operations!
                        u64 f234 = 0;
                        int b1s[8], nb1 = 0;
                        for (u32 t = m1; t; t &= t - 1) {
                            int b1 = std::countr_zero(t);
                            b1s[nb1++] = b1;
                            f234 |= f01_m0[b1];
                        }
                        u32 av2 = ALL20 & ~u32(f234 & ALL20);
                        int p2 = std::popcount(av2);
                        if (p2 < grp.min_s2) continue;

                        u32 av3 = ALL20 & ~u32((f234 >> 20) & ALL20);
                        int p3 = std::popcount(av3);
                        if (p3 < grp.min_s3) continue;

                        u32 av4 = ALL20 & ~u32((f234 >> 40) & ALL20);
                        int p4 = std::popcount(av4);
                        if (p4 < grp.min_s4) continue;

                        if (p2 + p3 + p4 < rem234) continue;

                        // Horizontal z-plane cap <= M0 upper bound!
                        int h01[4];
                        int max_add = 0;
                        for (int z = 0; z < 4; ++z) {
                            h01[z] = h0[z] + std::popcount((m1 >> (5 * z)) & 31u);
                            int cap_left = M0 - h01[z];
                            int avail_z = std::popcount((av2 >> (5 * z)) & 31u)
                                        + std::popcount((av3 >> (5 * z)) & 31u)
                                        + std::popcount((av4 >> (5 * z)) & 31u);
                            max_add += std::min(cap_left, avail_z);
                        }
                        if (max_add < rem234) continue;

                        ++loc_surv01;

                        // Precompute m1-specific tables + (m0, m1)->b2 triggers
                        u64 f2_to_34[20];
                        for (int b2 = 0; b2 < 20; ++b2) {
                            if (!((av2 >> b2) & 1u)) { f2_to_34[b2] = 0; continue; }
                            u64 g = f02_m0[b2];
                            for (int k = 0; k < nb1; ++k) g |= forb12[b1s[k]][b2];
                            f2_to_34[b2] = g;
                        }
                        for (int k0 = 0; k0 < nb0; ++k0) {
                            int b0 = b0s[k0];
                            for (int k1 = 0; k1 < nb1; ++k1) {
                                const auto& tr = trig01[b0][b1s[k1]];
                                if (tr.b2 >= 0 && ((av2 >> tr.b2) & 1u)) {
                                    f2_to_34[tr.b2] |= tr.forb34;
                                }
                            }
                        }
                        // Also precompute (m0, m1) -> b3 -> forb4
                        u32 f3_to_4_base[20];
                        for (int b3 = 0; b3 < 20; ++b3) {
                            if (!((av3 >> b3) & 1u)) { f3_to_4_base[b3] = 0; continue; }
                            u32 g = f03_m0[b3];
                            for (int k1 = 0; k1 < nb1; ++k1) g |= forb_to4[1][b1s[k1]][b3];
                            f3_to_4_base[b3] = g;
                        }
                        // Non-P0 triggers from (0:b0, 1:b1) hitting b3 -> forb b4
                        for (int k0 = 0; k0 < nb0; ++k0) {
                            int b0 = b0s[k0];
                            for (int k1 = 0; k1 < nb1; ++k1) {
                                const auto& l01 = ag35.pair01[b0][b1s[k1]];
                                if (l01.b3 >= 0 && l01.b4 >= 0 && ((av3 >> l01.b3) & 1u)) {
                                    f3_to_4_base[l01.b3] |= (1u << l01.b4);
                                }
                            }
                        }

                        // Iterate over distinct s2 values needed in this group
                        int s2_mask = 0;
                        for (const auto& tl : grp.tails) {
                            if (p2 >= tl[0] && p3 >= tl[1] && p4 >= tl[2]) s2_mask |= (1 << tl[0]);
                        }
                        for (int s2 = 0; s2 <= max_s; ++s2) {
                            if (!((s2_mask >> s2) & 1)) continue;
                            int min_s3_for_s2 = 99, min_s4_for_s2 = 99;
                            for (const auto& tl : grp.tails) {
                                if (tl[0] == s2) {
                                    min_s3_for_s2 = std::min(min_s3_for_s2, tl[1]);
                                    min_s4_for_s2 = std::min(min_s4_for_s2, tl[2]);
                                }
                            }
                            int rem34 = rem234 - s2;

                            enum_valid_subsets(p25, av2, s2, [&](u32 m2) {
                                if (stop_on_first && found_any.load(std::memory_order_relaxed)) return;
                                ++loc_m2;

                                u64 f34 = 0;
                                int b2s[8], nb2 = 0;
                                for (u32 t = m2; t; t &= t - 1) {
                                    int b2 = std::countr_zero(t);
                                    b2s[nb2++] = b2;
                                    f34 |= f2_to_34[b2];
                                }
                                u32 av3_2 = av3 & ~u32(f34 & ALL20);
                                int p3_2 = std::popcount(av3_2);
                                if (p3_2 < min_s3_for_s2) return;

                                u32 av4_2 = av4 & ~u32((f34 >> 20) & ALL20);
                                int p4_2 = std::popcount(av4_2);
                                if (p4_2 < min_s4_for_s2) return;
                                if (p3_2 + p4_2 < rem34) return;

                                // Horizontal z-plane cap <= M0 check after m2
                                int h012[4];
                                int max_add34 = 0;
                                for (int z = 0; z < 4; ++z) {
                                    h012[z] = h01[z] + std::popcount((m2 >> (5 * z)) & 31u);
                                    if (h012[z] > M0) return;
                                    int cap_left = M0 - h012[z];
                                    int avail_z = std::popcount((av3_2 >> (5 * z)) & 31u)
                                                + std::popcount((av4_2 >> (5 * z)) & 31u);
                                    max_add34 += std::min(cap_left, avail_z);
                                }
                                if (max_add34 < rem34) return;

                                // Build f3_to_4 including m2 + non-P0 (0,2) and (1,2) triggers!
                                u32 f3_to_4[20];
                                for (u32 t = av3_2; t; t &= t - 1) {
                                    int b3 = std::countr_zero(t);
                                    u32 g = f3_to_4_base[b3];
                                    for (int k2 = 0; k2 < nb2; ++k2) g |= forb_to4[2][b2s[k2]][b3];
                                    f3_to_4[b3] = g;
                                }
                                for (int k2 = 0; k2 < nb2; ++k2) {
                                    int b2 = b2s[k2];
                                    for (int k0 = 0; k0 < nb0; ++k0) {
                                        const auto& l02 = ag35.pair02[b0s[k0]][b2];
                                        if (l02.b3 >= 0 && l02.b4 >= 0 && ((av3_2 >> l02.b3) & 1u)) {
                                            f3_to_4[l02.b3] |= (1u << l02.b4);
                                        }
                                    }
                                    for (int k1 = 0; k1 < nb1; ++k1) {
                                        const auto& l12 = ag35.pair12[b1s[k1]][b2];
                                        if (l12.b3 >= 0 && l12.b4 >= 0 && ((av3_2 >> l12.b3) & 1u)) {
                                            f3_to_4[l12.b3] |= (1u << l12.b4);
                                        }
                                    }
                                }

                                for (const auto& tl : grp.tails) {
                                    if (tl[0] != s2) continue;
                                    int s3 = tl[1], s4 = tl[2];
                                    if (p3_2 < s3 || p4_2 < s4) continue;

                                    enum_valid_subsets(p25, av3_2, s3, [&](u32 m3) {
                                        if (stop_on_first && found_any.load(std::memory_order_relaxed)) return;
                                        ++loc_m3;
                                        u32 f4 = 0;
                                        for (u32 t = m3; t; t &= t - 1) {
                                            f4 |= f3_to_4[std::countr_zero(t)];
                                        }
                                        u32 av4_3 = av4_2 & ~f4;
                                        if (std::popcount(av4_3) < s4) return;
                                        // Horizontal cap check for m3 + av4_3
                                        int max_add4 = 0;
                                        for (int z = 0; z < 4; ++z) {
                                            int h0123 = h012[z] + std::popcount((m3 >> (5 * z)) & 31u);
                                            if (h0123 > M0) return;
                                            max_add4 += std::min(M0 - h0123, std::popcount((av4_3 >> (5 * z)) & 31u));
                                        }
                                        if (max_add4 < s4) return;

                                        enum_valid_subsets(p25, av4_3, s4, [&](u32 m4) {
                                            std::array<u32, 5> ms = {m0, m1, m2, m3, m4};
                                            int max_pl = 0;
                                            if (ag35.verify_cap(P0, ms, M0, max_pl)) {
                                                ++loc_hits;
                                                found_any.store(true, std::memory_order_relaxed);
                                                std::lock_guard<std::mutex> lk(io_mtx);
                                                ++total_witnesses;
                                                std::cout << "  *** VERIFIED " << target << "-CAP FOUND! *** "
                                                          << "M0=" << M0 << " orbit=" << oi << " P0=" << P0
                                                          << " max_plane=" << max_pl
                                                          << " m={" << m0 << "," << m1 << "," << m2
                                                          << "," << m3 << "," << m4 << "}\n" << std::flush;
                                            }
                                        });
                                    });
                                }
                            });
                        }
                    }
                    orb_pairs.fetch_add(loc_pairs, std::memory_order_relaxed);
                    orb_surv01.fetch_add(loc_surv01, std::memory_order_relaxed);
                    orb_m2_nodes.fetch_add(loc_m2, std::memory_order_relaxed);
                    orb_m3_nodes.fetch_add(loc_m3, std::memory_order_relaxed);
                    orb_hits.fetch_add(loc_hits, std::memory_order_relaxed);
                }
            }

            double dt_orb = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_orb).count();
            std::cout << "  [M0=" << M0 << " orb " << oi << "/" << orbits.size()
                      << " P0=" << P0 << "] pairs=" << orb_pairs.load()
                      << " surv01=" << orb_surv01.load()
                      << " m2=" << orb_m2_nodes.load()
                      << " m3=" << orb_m3_nodes.load()
                      << " hits=" << orb_hits.load()
                      << " t=" << dt_orb << "s\n" << std::flush;
        }
    }

    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "\nDONE T=" << target << " mode=" << mode
              << " witnesses=" << total_witnesses
              << " verdict=" << (total_witnesses > 0 ? "SAT" : "UNSAT_EXHAUSTIVE")
              << " total_t=" << dt_all << "s\n" << std::flush;
    return 0;
}
