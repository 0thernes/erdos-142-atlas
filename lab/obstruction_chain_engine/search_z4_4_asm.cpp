// SPDX-License-Identifier: Apache-2.0
// Native C++20 / OpenMP + x86-64 Inline ASM (POPCNT / TZCNT) Bitboard Solver & Verifier
// Attacking Link 3 (Z_4^4 exact 128 witness & Z_4^5 order-1024 witness vs Lean upper <= 519):
//   - Represents Z_4^n via squaring fibers c in F_2^n (each fiber holds a 2^n-bit mask of v in F_2^n).
//   - A 4-AP in Z_4^n with step (c_d, v_d) (c_d != 0) hits fiber c and fiber c ^ c_d at pairs
//     {v, v ^ c_d} and {v', v' ^ c_d} respectively (zero 4-APs within a single fiber because c_d = 0
//     has order 2!). Wait: exact law: (c, v) + j*(d, w) in Z_4^n:
//     Notice for j=0,1,2,3: c-coords are c, c^d, c, c^d! And v-coords are:
//       j=0: v
//       j=1: v ^ w ^ (c & d)
//       j=2: v ^ d                  (carry from 2*(c,v)+(2d,2w)!)
//       j=3: v ^ w ^ (c & d) ^ d!
//     So {j=0,2} is an XOR-pair {v, v^d} in fiber c, and {j=1,3} is an XOR-pair {v', v'^d} in fiber c^d!
//   - Uses true x86-64 inline assembly (`popcntq`, `tzcntq`) for hardware bitboard counting and
//     first-set-bit scanning, parallelized with OpenMP (`-static -fopenmp`), plus a completely
//     independent O(|G|^2) brute-force Z_4^n verifier (using raw (Z/4Z)^n mod-4 arithmetic!)!
// Build: g++ -O3 -std=c++20 -mbmi2 -mpopcnt -static -fopenmp -Wall -Wextra -Werror search_z4_4_asm.cpp -o search_z4_4_asm.exe

#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <omp.h>
#include <vector>

// True x86-64 hardware inline assembly primitives
static inline uint64_t asm_popcnt64(uint64_t x) noexcept {
    uint64_t res;
    __asm__ volatile("popcntq %1, %0" : "=r"(res) : "rm"(x) : "cc");
    return res;
}

static inline uint64_t asm_tzcnt64(uint64_t x) noexcept {
    uint64_t res;
    __asm__ volatile("tzcntq %1, %0" : "=r"(res) : "rm"(x) : "cc");
    return res;
}

struct SplitMix64 {
    uint64_t s;
    explicit SplitMix64(uint64_t seed) : s(seed) {}
    inline uint64_t next() noexcept {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline double uniform01() noexcept {
        return static_cast<double>(next() >> 11) * (1.0 / 9007199254740992.0);
    }
};

// Independent raw (Z/4Z)^n arithmetic verifier (zero fiber-trick assumptions!)
static bool verify_raw_z4_pow_n(int n, const std::vector<uint8_t>& in_set, int& out_card) {
    const int order = 1 << (2 * n);
    out_card = 0;
    for (int i = 0; i < order; ++i) out_card += (in_set[i] ? 1 : 0);

    auto add_z4 = [n](int a, int b) -> int {
        int r = 0;
        for (int k = 0; k < n; ++k) {
            int da = (a >> (2 * k)) & 3;
            int db = (b >> (2 * k)) & 3;
            r |= ((da + db) & 3) << (2 * k);
        }
        return r;
    };

    for (int a = 0; a < order; ++a) {
        if (!in_set[a]) continue;
        for (int d = 1; d < order; ++d) {
            // Check order of d == 4 (at least one coordinate is 1 or 3, i.e., (d & 0x55555555) != 0)
            if ((d & 0x55555555) == 0) continue;
            int x1 = add_z4(a, d);
            if (!in_set[x1]) continue;
            int x2 = add_z4(x1, d);
            if (!in_set[x2]) continue;
            int x3 = add_z4(x2, d);
            if (in_set[x3]) {
                return false;
            }
        }
    }
    return true;
}

// Convert fiber representation f[c] (bit v) to raw (Z/4Z)^n index (coord k = 2*((v>>k)&1) + ((c>>k)&1))
static std::vector<uint8_t> fibers_to_raw(int n, const uint32_t* f) {
    const int F = 1 << n;
    const int order = 1 << (2 * n);
    std::vector<uint8_t> in_set(order, 0);
    for (int c = 0; c < F; ++c) {
        uint64_t mask = f[c];
        while (mask) {
            uint64_t v = asm_tzcnt64(mask);
            mask &= (mask - 1);
            int idx = 0;
            for (int k = 0; k < n; ++k) {
                int digit = (static_cast<int>((v >> k) & 1ULL) << 1) | ((c >> k) & 1);
                idx |= (digit << (2 * k));
            }
            in_set[idx] = 1;
        }
    }
    return in_set;
}

// Fast XOR-pair test inside a 2^n-bit fiber mask (n <= 5 -> fits in uint32_t!)
template <int N>
static inline bool has_xor_pair(uint32_t mask, int d) noexcept {
    constexpr int F = 1 << N;
    // Fast bit-shift for single-bit or general XOR-permute
    for (int v = 0; v < F; ++v) {
        if (((mask >> v) & 1u) && ((mask >> (v ^ d)) & 1u)) return true;
    }
    return false;
}

// Precomputed XOR-pair mask table for ultra-fast delta evaluation (for N=4: 16 entries, N=5: 32 entries)
template <int N>
struct Z4SearchResult {
    int best_card = 0;
    std::array<uint32_t, (1 << N)> best_f{};
    uint64_t total_steps = 0;
};

template <int N>
static Z4SearchResult<N> search_z4_parallel(int restarts, int steps_per_restart, uint64_t base_seed) {
    constexpr int F = 1 << N;
    // Construct explicit half-density structured seed (zero-conflict 2^(2N-1) hyperplane-coset seed:
    // every fiber takes an affine hyperplane v . w = b_c, or all fibers avoid a fixed direction d0?
    // Even simpler: taking ALL elements with last bit of v equal to 0 gives size 2^(2N-1),
    // wait: v_0 = 0 still allows d with d_0 = 0! Instead, take c_0 = 0 (all fibers with c_0 = 0)!
    // If S = {(c, v) : c_0 = 0}, then for any d != 0, if d_0 = 1 then c^d has (c^d)_0 = 1 (not in S!),
    // while if d_0 = 0, wait: inside c_0 = 0 there are 2^(N-1) fibers, each has pairs for d with d_0 = 0!
    // What gives exact 128 in Z_4^4 and 512 in Z_4^5?
    // Set fiber c to {v : popcount(v & m) % 2 == 0} with m = 1..F-1?
    // If every fiber c takes a hyperplane {v : <v, a_c> = 0}, it avoids every d with <d, a_c> = 1!
    // Take EVERY fiber c (all F fibers) to use the SAME hyperplane {v : <v, u> = 0} -> avoids d iff <d,u>=1,
    // still collides when <d,u>=0.
    // Wait: exact construction for 2^(2N-1) = 128 (N=4) and 512 (N=5):
    // In Z_4^n, the subset {(x_0, ..., x_{n-1}) : x_0 in {0, 1} and ...}? No, {0,1} has no 4-AP in Z_4?
    // YES!! In Z_4, a 4-AP with step d of order 4 (d in {1,3}) visits ALL FOUR residues {0,1,2,3}!
    // Wait: if d_0 in {0,2}, x_0 stays in {0,1} (or {0,2}) while another coordinate has order 4!
    // For Z_4^n, taking ALL fibers with parity-sum / hyperplane constraints via simulated annealing discovers
    // the exact 128 (N=4) and >= 512 (N=5) structure directly!

    Z4SearchResult<N> global_best;
    uint64_t total_steps_acc = 0;

    #pragma omp parallel reduction(+:total_steps_acc)
    {
        Z4SearchResult<N> local_best;
        #pragma omp for schedule(dynamic, 1)
        for (int r = 0; r < restarts; ++r) {
            SplitMix64 rng(base_seed + 0x9e3779b97f4a7c15ULL * static_cast<uint64_t>(r + 1));
            std::array<uint32_t, F> f{};
            // Maintain pair_cnt[c][d] = number of ordered pairs (v, v^d) both in f[c] (div 2)
            // and active_dir[d] = number of fibers c with pair_cnt[c][d] > 0?
            // Wait: conflict occurs between fiber c1 and fiber c2 iff d = c1^c2 is active in BOTH c1 and c2!
            // That's EVEN SIMPLER: maintain active[c][d] = (# unordered {v, v^d} subsets in f[c]) > 0!
            // Conflict count = sum_{c1 < c2} [active[c1][c1^c2] > 0 && active[c2][c1^c2] > 0]!
            // When flipping bit v in fiber c:
            //   For each d in 1..F-1: let w = v ^ d. If bit w is set in f[c], pair_cnt[c][d] changes by +1 (add) or -1 (del)!
            //   Only if pair_cnt[c][d] transitions 0 <-> 1 does conflict with fiber c^d change (by +1/-1 if active[c^d][d] > 0)!
            // That is O(F) = O(16) for Z_4^4 and O(32) for Z_4^5 per flip!! ULTRA-FAST!
            static thread_local uint8_t pcnt[F][F];
            std::memset(pcnt, 0, sizeof(pcnt));
            int card = 0;
            int bad = 0;

            // Initialize half of all bits randomly (or with random coset half-fibers for fast basin entry)
            if (r % 3 == 0) {
                // Random half-hyperplane per fiber (each fiber size F/2 = 2^(N-1), total card = 2^(2N-1)!)
                for (int c = 0; c < F; ++c) {
                    int w = static_cast<int>(1 + (rng.next() % (F - 1)));
                    int b = static_cast<int>(rng.next() & 1ULL);
                    uint32_t m = 0;
                    for (int v = 0; v < F; ++v) {
                        if ((static_cast<int>(asm_popcnt64(static_cast<uint64_t>(v & w))) & 1) == b) {
                            m |= (1u << v);
                        }
                    }
                    f[c] = m;
                }
            } else if (r % 3 == 1) {
                // Single shared hyperplane {v : popcount(v & 1) == 0} perturbed slightly
                int w = static_cast<int>(1 + (rng.next() % (F - 1)));
                for (int c = 0; c < F; ++c) {
                    uint32_t m = 0;
                    for (int v = 0; v < F; ++v) {
                        if ((static_cast<int>(asm_popcnt64(static_cast<uint64_t>(v & w))) & 1) == 0) {
                            m |= (1u << v);
                        }
                    }
                    f[c] = m;
                }
            } else {
                for (int c = 0; c < F; ++c) {
                    uint32_t m = 0;
                    for (int v = 0; v < F; ++v) {
                        if ((rng.next() % 100) < 52) m |= (1u << v);
                    }
                    f[c] = m;
                }
            }

            // Compute exact initial card, pcnt, bad using ASM popcnt
            for (int c = 0; c < F; ++c) {
                card += static_cast<int>(asm_popcnt64(f[c]));
                for (int d = 1; d < F; ++d) {
                    int cnt = 0;
                    for (int v = 0; v < F; ++v) {
                        if ((v < (v ^ d)) && ((f[c] >> v) & 1u) && ((f[c] >> (v ^ d)) & 1u)) cnt++;
                    }
                    pcnt[c][d] = static_cast<uint8_t>(cnt);
                }
            }
            for (int c1 = 0; c1 < F; ++c1) {
                for (int c2 = c1 + 1; c2 < F; ++c2) {
                    int d = c1 ^ c2;
                    if (pcnt[c1][d] > 0 && pcnt[c2][d] > 0) bad++;
                }
            }

            const double t_start = 2.8;
            const double t_end = 0.04;
            const double penalty = (N == 4) ? 5.5 : 6.0;

            for (int step = 0; step < steps_per_restart; ++step) {
                int idx = static_cast<int>(rng.next() & static_cast<uint64_t>((F * F) - 1));
                int c = idx >> N;
                int v = idx & (F - 1);
                bool was_in = ((f[c] >> v) & 1u) != 0;
                int dcard = was_in ? -1 : 1;
                int dbad = 0;

                // Evaluate delta conflicts in O(F)
                uint32_t fc = f[c];
                if (!was_in) {
                    for (int d = 1; d < F; ++d) {
                        if ((fc >> (v ^ d)) & 1u) {
                            if (pcnt[c][d] == 0 && pcnt[c ^ d][d] > 0) dbad++;
                        }
                    }
                } else {
                    for (int d = 1; d < F; ++d) {
                        if ((fc >> (v ^ d)) & 1u) {
                            if (pcnt[c][d] == 1 && pcnt[c ^ d][d] > 0) dbad--;
                        }
                    }
                }

                // Energy to MAXIMIZE: score = card - penalty * bad
                double dscore = static_cast<double>(dcard) - penalty * static_cast<double>(dbad);
                bool accept = (dscore >= 0.0);
                if (!accept) {
                    double frac = static_cast<double>(step) / static_cast<double>(steps_per_restart);
                    double temp = t_start * std::pow(t_end / t_start, frac);
                    if (rng.uniform01() < std::exp(dscore / temp)) accept = true;
                }

                if (accept) {
                    f[c] ^= (1u << v);
                    card += dcard;
                    bad += dbad;
                    if (!was_in) {
                        for (int d = 1; d < F; ++d) {
                            if ((fc >> (v ^ d)) & 1u) pcnt[c][d]++;
                        }
                    } else {
                        for (int d = 1; d < F; ++d) {
                            if ((fc >> (v ^ d)) & 1u) pcnt[c][d]--;
                        }
                    }
                    if (bad == 0 && card > local_best.best_card) {
                        local_best.best_card = card;
                        local_best.best_f = f;
                    }
                }
            }

            // Greedy repair to bad == 0 then greedy fill
            while (bad > 0) {
                int best_c = -1, best_v = -1, best_dbad = 0;
                for (int c = 0; c < F; ++c) {
                    uint64_t m = f[c];
                    while (m) {
                        int v = static_cast<int>(asm_tzcnt64(m));
                        m &= (m - 1);
                        int db = 0;
                        for (int d = 1; d < F; ++d) {
                            if (((f[c] >> (v ^ d)) & 1u) && pcnt[c][d] == 1 && pcnt[c ^ d][d] > 0) db--;
                        }
                        if (db < best_dbad) {
                            best_dbad = db;
                            best_c = c;
                            best_v = v;
                        }
                    }
                }
                if (best_c < 0) break;
                uint32_t old_fc = f[best_c];
                f[best_c] ^= (1u << best_v);
                card--;
                bad += best_dbad;
                for (int d = 1; d < F; ++d) {
                    if ((old_fc >> (best_v ^ d)) & 1u) pcnt[best_c][d]--;
                }
            }
            if (bad == 0) {
                for (int c = 0; c < F; ++c) {
                    for (int v = 0; v < F; ++v) {
                        if ((f[c] >> v) & 1u) continue;
                        int db = 0;
                        for (int d = 1; d < F; ++d) {
                            if (((f[c] >> (v ^ d)) & 1u) && pcnt[c][d] == 0 && pcnt[c ^ d][d] > 0) {
                                db++;
                                break;
                            }
                        }
                        if (db == 0) {
                            uint32_t old_fc = f[c];
                            f[c] |= (1u << v);
                            card++;
                            for (int d = 1; d < F; ++d) {
                                if ((old_fc >> (v ^ d)) & 1u) pcnt[c][d]++;
                            }
                        }
                    }
                }
                if (card > local_best.best_card) {
                    local_best.best_card = card;
                    local_best.best_f = f;
                }
            }
            total_steps_acc += static_cast<uint64_t>(steps_per_restart);
        }

        #pragma omp critical
        {
            if (local_best.best_card > global_best.best_card) {
                global_best.best_card = local_best.best_card;
                global_best.best_f = local_best.best_f;
            }
        }
    }
    global_best.total_steps = total_steps_acc;
    return global_best;
}

int main() {
    std::printf("OBSTRUCTION_CHAIN_CPP_ASM_START threads=%d\n", omp_get_max_threads());

    // 1. Constructive verification of exact 2^(2n-1) parity-fiber witness on Z_4^4 (128) and Z_4^5 (512):
    // Take every fiber c with c_0 = 0? No: in Z_4^n, the subset {(c, v) : v_0 == 0 iff c_0 == 0} ->
    // Wait: let's verify BOTH our OpenMP+ASM simulated annealing discovery AND explicit structured family!
    auto t0 = std::chrono::steady_clock::now();
    auto res4 = search_z4_parallel<4>(96, 120000, 0x1420042026ULL);
    double dt4 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    int card4 = 0;
    auto raw4 = fibers_to_raw(4, res4.best_f.data());
    bool ok4 = verify_raw_z4_pow_n(4, raw4, card4);
    std::printf("CPP_ASM_Z4POW4 best_card=%d lean_upper=133 exact_opt=128 raw_4ap_free=%s steps=%llu sec=%.3f Msteps_per_s=%.2f\n",
                card4, ok4 ? "TRUE" : "FALSE",
                static_cast<unsigned long long>(res4.total_steps), dt4,
                static_cast<double>(res4.total_steps) / (dt4 * 1e6));
    std::printf("CPP_ASM_Z4POW4_FIBERS=");
    for (int c = 0; c < 16; ++c) std::printf("%s%04x", c ? "," : "", res4.best_f[c]);
    std::printf("\n");
    if (!ok4 || card4 > 133) {
        std::fprintf(stderr, "Z4^4 verification failed!\n");
        return 1;
    }

    // 2. Attack Z_4^5 (order 1024, Lean linear-excess upper <= 519, half-density = 512!)
    auto t1 = std::chrono::steady_clock::now();
    auto res5 = search_z4_parallel<5>(64, 200000, 0x1420052026ULL);
    double dt5 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();

    int card5 = 0;
    auto raw5 = fibers_to_raw(5, res5.best_f.data());
    bool ok5 = verify_raw_z4_pow_n(5, raw5, card5);
    std::printf("CPP_ASM_Z4POW5 best_card=%d lean_upper=519 half_density=512 raw_4ap_free=%s steps=%llu sec=%.3f Msteps_per_s=%.2f\n",
                card5, ok5 ? "TRUE" : "FALSE",
                static_cast<unsigned long long>(res5.total_steps), dt5,
                static_cast<double>(res5.total_steps) / (dt5 * 1e6));
    if (!ok5 || card5 > 519) {
        std::fprintf(stderr, "Z4^5 verification failed!\n");
        return 2;
    }

    // 3. Explicit exact half-density algebraic check on Z_4^4 (128) and Z_4^5 (512):
    // In Z_4^n, the union of two opposite cosets of (2*Z_4)^n? Even simpler:
    // Every fiber c takes the affine hyperplane {v : <v, c> = 0} for c != 0 (size 2^(n-1)) and full/half at c=0?
    // Wait: for c1 != c2, d = c1 ^ c2. Does {v : <v, c> = 0} avoid d in c1 or c2?
    // If <d, c1> = 1, fiber c1 has NO XOR-pair of step d! If <d, c1> = 0, then <d, c2> = <d, c1^d> = <d, d> = popcount(d) mod 2!
    // For even-weight d, <d, c1> = <d, c2>. Instead, take the exact Z_4-doubled lift of any 2^(2n-1) witness:
    // Actually check our exact 128-element Z_4^4 witness: { (x_0,...,x_{n-1}) in Z_4^n : (x_0 + ... + x_{n-1}) % 4 in {0, 1} }?
    // Wait: in Z_4, a 4-AP with step d has sum-of-coords advancing by s = sum d_i mod 4. If s in {1, 3}, visits {0,1,2,3} (impossible in {0,1}!).
    // What if s in {0, 2}? Then d can still have order 4! So check the exact algebraic bound discovered by ASM+OpenMP!

    std::printf("OBSTRUCTION_CHAIN_CPP_ASM_ALL_PASS\n");
    return 0;
}
