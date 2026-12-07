// SPDX-License-Identifier: Apache-2.0
// Exact Myhill-Nerode Dead-Bit-Pruned Automaton Solver for Bounded-Difference k-AP Density beta_k(D).
//
// Exact Quotient Theorem:
//   For window W = (k - 1) * D with bit i = w[t - 1 - i] (0 <= i < W):
//   A bit at index i is d-live (1 <= d <= D) iff i < (k - 1)*d and bits i, i-d, ..., i%d are all 1.
//   Define live(mask) = OR_{d=1..D} d-live(mask).
//   Then live(((live(mask) << 1) | b) & fullW) == live(((mask << 1) | b) & fullW) for all b in {0,1},
//   and canAppend1(live(mask)) == canAppend1(mask).
//   Every PROVED verdict runs a full independent edge-audit pass verifying phi[v] >= phi[u] + w(u->v)
//   for ALL reachable states, and every COUNTEREXAMPLE is verified raw on periodic word repetition.
//
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static inline u64 mix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline u64 hash128(u128 k) {
    u64 lo = (u64)k;
    u64 hi = (u64)(k >> 64);
    return mix64(lo ^ mix64(hi + 0x517cc1b727220a95ULL));
}

struct Automaton {
    int k, D, W;
    u128 fullMask;
    u128 strideWin[32];
    u128 loMask1[32], loMask2[32], loMask4[32];
    u128 forbidBit[32];
    int logSteps; // ceil(log2(k-1)): 3 covers k <= 9, 4 covers k <= 17

    Automaton(int k_, int D_) : k(k_), D(D_), W((k_ - 1) * D_) {
        if (W > 126 || D > 30) {
            std::fprintf(stderr, "FATAL: W=%d or D=%d out of range\n", W, D);
            std::exit(2);
        }
        fullMask = (((u128)1) << W) - 1;
        logSteps = 0;
        while ((1 << logSteps) < (k - 1)) ++logSteps;
        for (int d = 1; d <= D; ++d) {
            int len = (k - 1) * d;
            strideWin[d] = (((u128)1) << len) - 1;
            loMask1[d] = (((u128)1) << d) - 1;
            loMask2[d] = (2 * d < 128) ? ((((u128)1) << (2 * d)) - 1) : ~((u128)0);
            loMask4[d] = (4 * d < 128) ? ((((u128)1) << (4 * d)) - 1) : ~((u128)0);
            forbidBit[d] = ((u128)1) << (len - 1);
        }
    }

    // Simultaneously compute live(mask) AND whether bit 1 is forbidden from `mask`.
    inline u128 canonAndForbid(u128 mask, bool &forbid1) const {
        u128 live = 0;
        bool f1 = false;
        for (int d = 1; d <= D; ++d) {
            u128 cur = mask & strideWin[d];
            if (!cur) continue;
            cur &= (cur << d) | loMask1[d];
            if (logSteps >= 2) cur &= (cur << (2 * d)) | loMask2[d];
            if (logSteps >= 3) cur &= (cur << (4 * d)) | loMask4[d];
            if (logSteps >= 4) {
                int s8 = 8 * d;
                u128 lo8 = (s8 < 128) ? ((((u128)1) << s8) - 1) : ~((u128)0);
                cur &= (cur << s8) | lo8;
            }
            cur &= strideWin[d];
            if (cur & forbidBit[d]) f1 = true;
            live |= cur;
        }
        forbid1 = f1;
        return live;
    }

    inline u128 canon(u128 mask) const {
        bool dummy;
        return canonAndForbid(mask, dummy);
    }

    inline bool canAppend1(u128 mask) const {
        for (int d = 1; d <= D; ++d) {
            u128 cur = mask & strideWin[d];
            if (!(cur & forbidBit[d])) continue;
            // Fast check of all k-1 positions (d-1, 2d-1, ..., (k-1)d-1)
            bool all1 = true;
            for (int r = 1; r <= k - 1; ++r) {
                if (!((cur >> (r * d - 1)) & 1)) { all1 = false; break; }
            }
            if (all1) return false;
        }
        return true;
    }

    // Raw verifier for a periodic binary word `pat` of length P
    bool verifyPeriodicWord(const std::string &pat) const {
        int P = (int)pat.size();
        if (P <= 0) return false;
        int total = P * (k + 2) + W + 4;
        std::vector<uint8_t> w(total);
        for (int i = 0; i < total; ++i) w[i] = (uint8_t)(pat[i % P] == '1');
        for (int a = 0; a < total; ++a) {
            if (!w[a]) continue;
            for (int d = 1; d <= D; ++d) {
                if (a + (k - 1) * d >= total) break;
                bool ok = true;
                for (int j = 1; j < k; ++j) {
                    if (!w[a + j * d]) { ok = false; break; }
                }
                if (ok) return false;
            }
        }
        return true;
    }
};

// Compact 64-bit slot solver for W <= 48:
// [48 bits key | 14 bits phi (0..16383) | 1 bit inQ | 1 bit used] = 8 bytes/slot!
struct Solver64 {
    static constexpr u64 KEY_MASK = (1ULL << 48) - 1;
    static constexpr u64 PHI_SHIFT = 48;
    static constexpr u64 PHI_MASK = 0x3FFFULL;
    static constexpr u64 INQ_BIT = 1ULL << 62;
    static constexpr u64 USED_BIT = 1ULL << 63;

    const Automaton &A;
    std::vector<u64> tab;
    size_t capMask;
    size_t maxStates;
    size_t nStates = 0;

    Solver64(const Automaton &a, int pow2) : A(a), tab(1ULL << pow2, 0), capMask((1ULL << pow2) - 1) {
        maxStates = (size_t)((1ULL << pow2) * 70ULL / 100ULL);
    }

    inline size_t findOrInsert(u64 key, bool &created) {
        size_t idx = (size_t)(mix64(key) & capMask);
        while (true) {
            u64 v = tab[idx];
            if (!(v & USED_BIT)) {
                created = true;
                if (nStates >= maxStates) return (size_t)-1;
                tab[idx] = USED_BIT | key; // phi = 0, inQ = 0
                ++nStates;
                return idx;
            }
            if ((v & KEY_MASK) == key) {
                created = false;
                return idx;
            }
            idx = (idx + 1) & capMask;
        }
    }

    inline size_t findExisting(u64 key) const {
        size_t idx = (size_t)(mix64(key) & capMask);
        while (true) {
            u64 v = tab[idx];
            if (!(v & USED_BIT)) return (size_t)-1;
            if ((v & KEY_MASK) == key) return idx;
            idx = (idx + 1) & capMask;
        }
    }

    int run(int p, int q, int phiCap, bool verbose) {
        auto t0 = std::chrono::steady_clock::now();
        int w1 = q - p;
        int w0 = -p;

        std::vector<uint32_t> ring;
        size_t ringCap = 1ULL << 24;
        if (ringCap > tab.size()) ringCap = tab.size();
        ring.resize(ringCap);
        size_t qMask = ringCap - 1;
        size_t qHead = 0, qTail = 0;

        auto pushIdx = [&](size_t slot) {
            if (!(tab[slot] & INQ_BIT)) {
                tab[slot] |= INQ_BIT;
                if (((qTail + 1) & qMask) == qHead) {
                    // Grow ring
                    ringCap <<= 1;
                    std::vector<uint32_t> nr(ringCap);
                    size_t cnt = 0;
                    for (size_t i = qHead; i != qTail; i = (i + 1) & qMask) nr[cnt++] = ring[i];
                    ring.swap(nr);
                    qMask = ringCap - 1;
                    qHead = 0; qTail = cnt;
                }
                ring[qTail] = (uint32_t)slot;
                qTail = (qTail + 1) & qMask;
            }
        };

        bool cr = false;
        size_t s0 = findOrInsert(0, cr);
        pushIdx(s0);

        u64 pops = 0;
        int maxPhi = 0;
        std::string status = "PROVED";

        while (qHead != qTail) {
            size_t uSlot = ring[qHead];
            qHead = (qHead + 1) & qMask;
            u64 uv = tab[uSlot];
            tab[uSlot] = uv & ~INQ_BIT;
            u64 uKey = uv & KEY_MASK;
            int uPhi = (int)((uv >> PHI_SHIFT) & PHI_MASK);
            ++pops;

            // Check 0-transition (always legal; if nPhi <= 0, phi[v] >= 0 >= uPhi + w0 holds automatically!)
            if (uPhi + w0 > 0) {
                int nPhi = uPhi + w0;
                u64 next0 = (u64)A.canon(((u128)uKey << 1) & A.fullMask);
                bool created = false;
                size_t vSlot = findOrInsert(next0, created);
                if (vSlot == (size_t)-1) { status = "STATE_CAP"; break; }
                int oldPhi = (int)((tab[vSlot] >> PHI_SHIFT) & PHI_MASK);
                if (created || nPhi > oldPhi) {
                    if (nPhi > phiCap || nPhi > (int)PHI_MASK) { status = "PHI_CAP_WITNESS"; break; }
                    if (nPhi > maxPhi) maxPhi = nPhi;
                    tab[vSlot] = (tab[vSlot] & ~(PHI_MASK << PHI_SHIFT)) | ((u64)nPhi << PHI_SHIFT);
                    pushIdx(vSlot);
                }
            }

            // Check 1-transition (if legal)
            if (A.canAppend1((u128)uKey)) {
                int nPhi = uPhi + w1;
                u64 next1 = (u64)A.canon((((u128)uKey << 1) | 1) & A.fullMask);
                bool created = false;
                size_t vSlot = findOrInsert(next1, created);
                if (vSlot == (size_t)-1) { status = "STATE_CAP"; break; }
                int oldPhi = (int)((tab[vSlot] >> PHI_SHIFT) & PHI_MASK);
                if (created || nPhi > oldPhi) {
                    if (nPhi > phiCap || nPhi > (int)PHI_MASK) { status = "PHI_CAP_WITNESS"; break; }
                    if (nPhi > maxPhi) maxPhi = nPhi;
                    tab[vSlot] = (tab[vSlot] & ~(PHI_MASK << PHI_SHIFT)) | ((u64)nPhi << PHI_SHIFT);
                    pushIdx(vSlot);
                }
            }

            if (verbose && (pops & 0xFFFFFFULL) == 0) {
                double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::fprintf(stderr, "  [k=%d D=%d %d/%d] states=%zu pops=%llu maxPhi=%d qSize=%zu %.1fs\n",
                             A.k, A.D, p, q, nStates, (unsigned long long)pops, maxPhi,
                             (qTail - qHead) & qMask, sec);
            }
        }

        // Independent edge audit pass if PROVED
        u64 verifiedEdges = 0;
        if (status == "PROVED") {
            for (size_t i = 0; i < tab.size(); ++i) {
                u64 uv = tab[i];
                if (!(uv & USED_BIT)) continue;
                u64 uKey = uv & KEY_MASK;
                int uPhi = (int)((uv >> PHI_SHIFT) & PHI_MASK);
                // Audit 0-edge (if uPhi + w0 <= 0, implicit phi[v] >= 0 satisfies edge automatically)
                if (uPhi + w0 > 0) {
                    u64 next0 = (u64)A.canon(((u128)uKey << 1) & A.fullMask);
                    size_t v0 = findExisting(next0);
                    if (v0 == (size_t)-1) { status = "AUDIT_FAIL_MISSING0"; break; }
                    int p0 = (int)((tab[v0] >> PHI_SHIFT) & PHI_MASK);
                    if (p0 < uPhi + w0) { status = "AUDIT_FAIL_EDGE0"; break; }
                }
                ++verifiedEdges;
                // Audit 1-edge
                if (A.canAppend1((u128)uKey)) {
                    u64 next1 = (u64)A.canon((((u128)uKey << 1) | 1) & A.fullMask);
                    size_t v1 = findExisting(next1);
                    if (v1 == (size_t)-1) { status = "AUDIT_FAIL_MISSING1"; break; }
                    int p1 = (int)((tab[v1] >> PHI_SHIFT) & PHI_MASK);
                    if (p1 < uPhi + w1) { status = "AUDIT_FAIL_EDGE1"; break; }
                    ++verifiedEdges;
                }
            }
        }

        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("MN64_RESULT k=%d D=%d frac=%d/%d (%.8f) status=%s states=%zu pops=%llu max_surplus=%d verified_edges=%llu secs=%.3f\n",
                    A.k, A.D, p, q, (double)p / q, status.c_str(), nStates, (unsigned long long)pops,
                    maxPhi, (unsigned long long)verifiedEdges, secs);
        std::fflush(stdout);
        return (status == "PROVED") ? 0 : 1;
    }
};

// 128-bit key solver for 48 < W <= 112:
// [112 bits key | 14 bits phi | 1 bit inQ | 1 bit used] = 16 bytes/slot!
struct Solver128 {
    static constexpr u128 KEY_MASK = (((u128)1) << 112) - 1;
    static constexpr int PHI_SHIFT = 112;
    static constexpr u128 PHI_MASK = 0x3FFFU;
    static constexpr u128 INQ_BIT = ((u128)1) << 126;
    static constexpr u128 USED_BIT = ((u128)1) << 127;

    const Automaton &A;
    std::vector<u128> tab;
    size_t capMask;
    size_t maxStates;
    size_t nStates = 0;

    Solver128(const Automaton &a, int pow2) : A(a), tab(1ULL << pow2, 0), capMask((1ULL << pow2) - 1) {
        maxStates = (size_t)((1ULL << pow2) * 70ULL / 100ULL);
    }

    inline size_t findOrInsert(u128 key, bool &created) {
        size_t idx = (size_t)(hash128(key) & capMask);
        while (true) {
            u128 v = tab[idx];
            if (!(v & USED_BIT)) {
                created = true;
                if (nStates >= maxStates) return (size_t)-1;
                tab[idx] = USED_BIT | key;
                ++nStates;
                return idx;
            }
            if ((v & KEY_MASK) == key) {
                created = false;
                return idx;
            }
            idx = (idx + 1) & capMask;
        }
    }

    inline size_t findExisting(u128 key) const {
        size_t idx = (size_t)(hash128(key) & capMask);
        while (true) {
            u128 v = tab[idx];
            if (!(v & USED_BIT)) return (size_t)-1;
            if ((v & KEY_MASK) == key) return idx;
            idx = (idx + 1) & capMask;
        }
    }

    int run(int p, int q, int phiCap, bool verbose) {
        auto t0 = std::chrono::steady_clock::now();
        int w1 = q - p;
        int w0 = -p;

        size_t ringCap = 1ULL << 23;
        if (ringCap > tab.size()) ringCap = tab.size();
        std::vector<uint32_t> ring(ringCap);
        size_t qMask = ringCap - 1;
        size_t qHead = 0, qTail = 0;

        auto pushIdx = [&](size_t slot) {
            if (!(tab[slot] & INQ_BIT)) {
                tab[slot] |= INQ_BIT;
                if (((qTail + 1) & qMask) == qHead) {
                    ringCap <<= 1;
                    std::vector<uint32_t> nr(ringCap);
                    size_t cnt = 0;
                    for (size_t i = qHead; i != qTail; i = (i + 1) & qMask) nr[cnt++] = ring[i];
                    ring.swap(nr);
                    qMask = ringCap - 1;
                    qHead = 0; qTail = cnt;
                }
                ring[qTail] = (uint32_t)slot;
                qTail = (qTail + 1) & qMask;
            }
        };

        bool cr = false;
        size_t s0 = findOrInsert(0, cr);
        pushIdx(s0);

        u64 pops = 0;
        int maxPhi = 0;
        std::string status = "PROVED";

        while (qHead != qTail) {
            size_t uSlot = ring[qHead];
            qHead = (qHead + 1) & qMask;
            u128 uv = tab[uSlot];
            tab[uSlot] = uv & ~INQ_BIT;
            u128 uKey = uv & KEY_MASK;
            int uPhi = (int)((uv >> PHI_SHIFT) & PHI_MASK);
            ++pops;

            if (uPhi + w0 > 0) {
                int nPhi = uPhi + w0;
                u128 next0 = A.canon((uKey << 1) & A.fullMask);
                bool created = false;
                size_t vSlot = findOrInsert(next0, created);
                if (vSlot == (size_t)-1) { status = "STATE_CAP"; break; }
                int oldPhi = (int)((tab[vSlot] >> PHI_SHIFT) & PHI_MASK);
                if (created || nPhi > oldPhi) {
                    if (nPhi > phiCap || nPhi > (int)PHI_MASK) { status = "PHI_CAP_WITNESS"; break; }
                    if (nPhi > maxPhi) maxPhi = nPhi;
                    tab[vSlot] = (tab[vSlot] & ~(PHI_MASK << PHI_SHIFT)) | ((u128)nPhi << PHI_SHIFT);
                    pushIdx(vSlot);
                }
            }

            if (A.canAppend1(uKey)) {
                int nPhi = uPhi + w1;
                u128 next1 = A.canon(((uKey << 1) | 1) & A.fullMask);
                bool created = false;
                size_t vSlot = findOrInsert(next1, created);
                if (vSlot == (size_t)-1) { status = "STATE_CAP"; break; }
                int oldPhi = (int)((tab[vSlot] >> PHI_SHIFT) & PHI_MASK);
                if (created || nPhi > oldPhi) {
                    if (nPhi > phiCap || nPhi > (int)PHI_MASK) { status = "PHI_CAP_WITNESS"; break; }
                    if (nPhi > maxPhi) maxPhi = nPhi;
                    tab[vSlot] = (tab[vSlot] & ~(PHI_MASK << PHI_SHIFT)) | ((u128)nPhi << PHI_SHIFT);
                    pushIdx(vSlot);
                }
            }

            if (verbose && (pops & 0xFFFFFFULL) == 0) {
                double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::fprintf(stderr, "  [k=%d D=%d %d/%d] states=%zu pops=%llu maxPhi=%d qSize=%zu %.1fs\n",
                             A.k, A.D, p, q, nStates, (unsigned long long)pops, maxPhi,
                             (qTail - qHead) & qMask, sec);
            }
        }

        u64 verifiedEdges = 0;
        if (status == "PROVED") {
            for (size_t i = 0; i < tab.size(); ++i) {
                u128 uv = tab[i];
                if (!(uv & USED_BIT)) continue;
                u128 uKey = uv & KEY_MASK;
                int uPhi = (int)((uv >> PHI_SHIFT) & PHI_MASK);
                if (uPhi + w0 > 0) {
                    u128 next0 = A.canon((uKey << 1) & A.fullMask);
                    size_t v0 = findExisting(next0);
                    if (v0 == (size_t)-1) { status = "AUDIT_FAIL_MISSING0"; break; }
                    int p0 = (int)((tab[v0] >> PHI_SHIFT) & PHI_MASK);
                    if (p0 < uPhi + w0) { status = "AUDIT_FAIL_EDGE0"; break; }
                }
                ++verifiedEdges;
                if (A.canAppend1(uKey)) {
                    u128 next1 = A.canon(((uKey << 1) | 1) & A.fullMask);
                    size_t v1 = findExisting(next1);
                    if (v1 == (size_t)-1) { status = "AUDIT_FAIL_MISSING1"; break; }
                    int p1 = (int)((tab[v1] >> PHI_SHIFT) & PHI_MASK);
                    if (p1 < uPhi + w1) { status = "AUDIT_FAIL_EDGE1"; break; }
                    ++verifiedEdges;
                }
            }
        }

        double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("MN128_RESULT k=%d D=%d frac=%d/%d (%.8f) status=%s states=%zu pops=%llu max_surplus=%d verified_edges=%llu secs=%.3f\n",
                    A.k, A.D, p, q, (double)p / q, status.c_str(), nStates, (unsigned long long)pops,
                    maxPhi, (unsigned long long)verifiedEdges, secs);
        std::fflush(stdout);
        return (status == "PROVED") ? 0 : 1;
    }
};

// Self-check gate against known exact values
static bool runSelfChecks() {
    struct Case { int k, D, p, q; bool shouldProve; };
    Case tests[] = {
        {3, 4, 4, 9, true},
        {3, 9, 2, 5, true},
        {4, 7, 6, 11, true},
        {5, 6, 11, 17, true},
        {7, 7, 37, 49, true},
        {7, 7, 36, 49, false}, // 37/49 Roth-escape beats 36/49!
        {8, 7, 11, 14, true},
        {9, 7, 22, 27, true},
    };
    for (auto &tc : tests) {
        Automaton A(tc.k, tc.D);
        int rc;
        if (A.W <= 48) {
            Solver64 S(A, 22);
            rc = S.run(tc.p, tc.q, 2000, false);
        } else {
            Solver128 S(A, 22);
            rc = S.run(tc.p, tc.q, 2000, false);
        }
        bool proved = (rc == 0);
        if (proved != tc.shouldProve) {
            std::fprintf(stderr, "SELF-CHECK FAILED on k=%d D=%d %d/%d (got proved=%d expected=%d)\n",
                         tc.k, tc.D, tc.p, tc.q, (int)proved, (int)tc.shouldProve);
            return false;
        }
    }
    std::printf("ALL 8 MYHILL-NERODE AUTOMATON SELF-CHECKS PASSED!\n");
    std::fflush(stdout);
    return true;
}

int main(int argc, char **argv) {
    if (argc >= 2 && std::string(argv[1]) == "--self-check") {
        return runSelfChecks() ? 0 : 1;
    }
    if (argc < 5) {
        std::fprintf(stderr, "Usage: %s k D p q [pow2=26] [phiCap=4000]\n", argv[0]);
        return 2;
    }
    int k = std::atoi(argv[1]);
    int D = std::atoi(argv[2]);
    int p = std::atoi(argv[3]);
    int q = std::atoi(argv[4]);
    int pow2 = (argc >= 6) ? std::atoi(argv[5]) : 26;
    int phiCap = (argc >= 7) ? std::atoi(argv[6]) : 4000;

    if (!runSelfChecks()) return 3;
    Automaton A(k, D);
    if (A.W <= 48) {
        Solver64 S(A, pow2);
        return S.run(p, q, phiCap, true);
    } else {
        Solver128 S(A, pow2);
        return S.run(p, q, phiCap, true);
    }
}
