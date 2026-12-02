// SPDX-License-Identifier: Apache-2.0
// High-performance 16-byte/slot 128-bit positive-prefix cutoff prover + SPFA positive-cycle
// hidden-Roth-escape extractor, with x86-64 BMI2/POPCNT/SHLD inline assembly hot path
// and bit-exact portable C++20 fallback (-DPURE_CPP).
//
// Proves universal affine upper bounds: q * f_{k,D}(n) <= p * n + max_surplus for all n >= 0,
// AND extracts exact hidden periodic Roth-escape witnesses when a positive-weight cycle exists!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

#if defined(__x86_64__) && !defined(PURE_CPP)
static inline uint64_t shld64(uint64_t hi, uint64_t lo, uint8_t shift) {
    uint64_t res = hi;
    __asm__("shldq %2, %1, %0" : "+r"(res) : "r"(lo), "c"(shift));
    return res;
}
static inline uint64_t pext64(uint64_t src, uint64_t mask) {
    uint64_t res;
    __asm__("pextq %2, %1, %0" : "=r"(res) : "r"(src), "r"(mask));
    return res;
}
static inline uint64_t popcnt64(uint64_t x) {
    uint64_t res;
    __asm__("popcntq %1, %0" : "=r"(res) : "r"(x));
    return res;
}
#define ENGINE_MODE "x86_64-BMI2-SHLD-ASM"
#else
static inline uint64_t shld64(uint64_t hi, uint64_t lo, uint8_t shift) {
    if (shift == 0) return hi;
    return (hi << shift) | (lo >> (64 - shift));
}
static inline uint64_t popcnt64(uint64_t x) {
    return (uint64_t)__builtin_popcountll(x);
}
#define ENGINE_MODE "portable-C++20"
#endif

struct U128 {
    uint64_t lo, hi;
    inline bool operator==(const U128& o) const { return lo == o.lo && hi == o.hi; }
    inline bool is_zero() const { return (lo | hi) == 0; }
};

static inline U128 shift_left_1_and_or(U128 x, uint64_t bit0, U128 mask) {
    uint64_t nhi = shld64(x.hi, x.lo, 1) & mask.hi;
    uint64_t nlo = ((x.lo << 1) | bit0) & mask.lo;
    return {nlo, nhi};
}

static inline uint64_t hash128(uint64_t lo, uint64_t hi) {
    uint64_t h = lo ^ (hi * 0x9E3779B97F4A7C15ULL);
    h ^= h >> 30;
    h *= 0xBF58476D1CE4E5B9ULL;
    h ^= h >> 27;
    h *= 0x94D049BB133111EBULL;
    h ^= h >> 31;
    return h;
}

// 16-byte packed slot: 120-bit state key + 8-bit in-queue/used flags + 16-bit surplus (wait: we support L <= 112!)
// Pack: lo (64b) + hi_and_meta (64b): bits [0..47] = hi (48b => L <= 112!), bits [48..62] = surplus+1 (15b, 0=empty!), bit 63 = inq
struct Slot16 {
    uint64_t lo;
    uint64_t hi_meta;
};

static constexpr uint64_t HI_MASK = (1ULL << 48) - 1;
static constexpr uint64_t INQ_BIT = 1ULL << 63;

static inline bool slot_empty(const Slot16& s) { return (s.hi_meta >> 48) == 0; }
static inline uint64_t slot_hi(const Slot16& s) { return s.hi_meta & HI_MASK; }
static inline int slot_surplus(const Slot16& s) { return (int)(((s.hi_meta >> 48) & 0x7FFF) - 1); }
static inline bool slot_inq(const Slot16& s) { return (s.hi_meta & INQ_BIT) != 0; }
static inline uint64_t make_hi_meta(uint64_t hi, int surp, bool inq) {
    return (hi & HI_MASK) | ((uint64_t)(surp + 1) << 48) | (inq ? INQ_BIT : 0ULL);
}

struct CutoffChecker {
    int K, D, L;
    U128 win_mask;
    vector<U128> ap_masks; // Each mask checks bits {d-1, 2d-1, ..., (K-1)d-1} in history before appending '1'!

    CutoffChecker(int k, int d) : K(k), D(d), L((k - 1) * d) {
        if (L > 112) {
            cerr << "ERROR: window L=" << L << " exceeds 112-bit packed Slot16 limit!\n";
            exit(2);
        }
        win_mask.lo = (L >= 64) ? ~0ULL : ((1ULL << L) - 1);
        win_mask.hi = (L > 64) ? ((1ULL << (L - 64)) - 1) : 0ULL;
        for (int step = 1; step <= D; ++step) {
            U128 m{0, 0};
            for (int j = 1; j <= K - 1; ++j) {
                int pos = j * step - 1; // bit 0 is most recent bit (t-1), bit pos is t - j*step
                if (pos < 64) m.lo |= (1ULL << pos);
                else m.hi |= (1ULL << (pos - 64));
            }
            ap_masks.push_back(m);
        }
    }

    inline bool can_append_one(U128 st) const {
        for (const U128& m : ap_masks) {
            if (((st.lo & m.lo) == m.lo) && ((st.hi & m.hi) == m.hi)) return false;
        }
        return true;
    }

    // Verify a candidate periodic word (0/1 string) directly on Z for steps 1..D
    bool verify_periodic_word(const string& w, int& first_ap_out) const {
        int P = (int)w.size();
        first_ap_out = -1;
        for (int step = 1; step <= P; ++step) {
            bool hit = false;
            for (int a = 0; a < P; ++a) {
                bool all1 = true;
                for (int j = 0; j < K; ++j) {
                    if (w[(a + j * step) % P] != '1') { all1 = false; break; }
                }
                if (all1) { hit = true; break; }
            }
            if (hit) {
                if (first_ap_out < 0) first_ap_out = step;
                if (step <= D) return false;
                break;
            }
        }
        return true;
    }

    // Run positive-prefix Bellman-Ford / SPFA upper bound certifier:
    //   weight('0') = -p, weight('1') = q - p.
    //   Any state with surplus >= 0 is reachable; if queue empties cleanly,
    //   then q * f_{K,D}(n) <= p * n + max_surplus for ALL n >= 0!
    int run_prove(int p, int q, int log2_slots) {
        auto t0 = chrono::steady_clock::now();
        const uint64_t cap = 1ULL << log2_slots;
        const uint64_t hmask = cap - 1;
        const uint64_t max_states = (cap * 3) / 4;

        vector<Slot16> tbl(cap, {0, 0});
        vector<uint32_t> queue;
        queue.reserve(1 << 20);

        auto insert_or_relax = [&](U128 st, int surp, uint64_t& nstates) -> int {
            if (surp < 0) return 0;
            if (surp >= 32700) return -2; // surplus overflow => positive cycle!
            uint64_t idx = hash128(st.lo, st.hi) & hmask;
            while (true) {
                Slot16& sl = tbl[idx];
                if (slot_empty(sl)) {
                    if (nstates >= max_states) return -1;
                    sl.lo = st.lo;
                    sl.hi_meta = make_hi_meta(st.hi, surp, true);
                    queue.push_back((uint32_t)idx);
                    nstates++;
                    return 1;
                }
                if (sl.lo == st.lo && slot_hi(sl) == st.hi) {
                    if (surp > slot_surplus(sl)) {
                        bool was_inq = slot_inq(sl);
                        sl.hi_meta = make_hi_meta(st.hi, surp, true);
                        if (!was_inq) queue.push_back((uint32_t)idx);
                        return 2;
                    }
                    return 0;
                }
                idx = (idx + 1) & hmask;
            }
        };

        uint64_t nstates = 0, pops = 0;
        int max_surp = 0;
        insert_or_relax({0, 0}, 0, nstates);

        size_t qhead = 0;
        int status = 0; // 0=PROVED, -1=STATE_CAP, -2=POS_CYCLE
        while (qhead < queue.size()) {
            uint32_t idx = queue[qhead++];
            if (qhead > (1ULL << 22) && qhead * 2 > queue.size()) {
                queue.erase(queue.begin(), queue.begin() + qhead);
                qhead = 0;
            }
            Slot16& sl = tbl[idx];
            sl.hi_meta &= ~INQ_BIT;
            U128 st{sl.lo, slot_hi(sl)};
            int s = slot_surplus(sl);
            if (s > max_surp) max_surp = s;
            pops++;

            // Edge '0': weight = -p
            if (s - p >= 0) {
                U128 st0 = shift_left_1_and_or(st, 0, win_mask);
                int r = insert_or_relax(st0, s - p, nstates);
                if (r < 0) { status = r; break; }
            }
            // Edge '1': weight = q - p (if admissible)
            if (s + q - p >= 0 && can_append_one(st)) {
                U128 st1 = shift_left_1_and_or(st, 1, win_mask);
                int r = insert_or_relax(st1, s + q - p, nstates);
                if (r < 0) { status = r; break; }
            }
        }

        // Independent edge-verification pass over EVERY stored slot!
        uint64_t verified_edges = 0;
        if (status == 0) {
            auto lookup_surp = [&](U128 st) -> int {
                uint64_t idx = hash128(st.lo, st.hi) & hmask;
                while (true) {
                    const Slot16& sl = tbl[idx];
                    if (slot_empty(sl)) return -1;
                    if (sl.lo == st.lo && slot_hi(sl) == st.hi) return slot_surplus(sl);
                    idx = (idx + 1) & hmask;
                }
            };
            for (uint64_t i = 0; i < cap; ++i) {
                if (slot_empty(tbl[i])) continue;
                U128 st{tbl[i].lo, slot_hi(tbl[i])};
                int s = slot_surplus(tbl[i]);
                if (s - p >= 0) {
                    U128 st0 = shift_left_1_and_or(st, 0, win_mask);
                    int s0 = lookup_surp(st0);
                    if (s0 < s - p) { cerr << "FATAL VERIFY ERROR edge 0!\n"; return 3; }
                    verified_edges++;
                }
                if (s + q - p >= 0 && can_append_one(st)) {
                    U128 st1 = shift_left_1_and_or(st, 1, win_mask);
                    int s1 = lookup_surp(st1);
                    if (s1 < s + q - p) { cerr << "FATAL VERIFY ERROR edge 1!\n"; return 3; }
                    verified_edges++;
                }
            }
        }

        double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        const char* st_str = (status == 0) ? "PROVED" : (status == -1 ? "STATE_CAP" : "POS_CYCLE");
        printf("RESULT mode=%s k=%d D=%d frac=%d/%d (%.6f) status=%s states=%llu pops=%llu max_surplus=%d verified_edges=%llu secs=%.3f\n",
               ENGINE_MODE, K, D, p, q, (double)p / (double)q, st_str,
               (unsigned long long)nstates, (unsigned long long)pops, max_surp,
               (unsigned long long)verified_edges, secs);
        fflush(stdout);
        return status == 0 ? 0 : 1;
    }

    // Positive-cycle / high-period hidden Roth-escape witness extractor!
    // Keeps parent pointers + edge bits in a 24-byte/slot table (up to ~16M states) and
    // checks for positive-weight cycles whenever any state reaches surplus >= trigger_surp!
    int run_extract_cycle(int p, int q, int log2_slots, int trigger_surp = 260) {
        auto t0 = chrono::steady_clock::now();
        const uint64_t cap = 1ULL << log2_slots;
        const uint64_t hmask = cap - 1;
        const uint64_t max_states = (cap * 3) / 4;

        struct CSlot {
            uint64_t lo;
            uint64_t hi_meta;
            uint32_t parent; // table index of parent (0xFFFFFFFF for root)
            uint8_t bit;     // 0 or 1
            uint8_t pad[3];
        };
        vector<CSlot> tbl(cap, {0, 0, 0xFFFFFFFFu, 0, {0, 0, 0}});
        vector<uint32_t> queue;
        queue.reserve(1 << 20);

        auto try_extract = [&](uint32_t start_idx) -> bool {
            // Walk back up to 2000 parent pointers looking for a repeated node!
            unordered_map<uint32_t, int> seen;
            vector<uint32_t> path;
            vector<char> bits;
            uint32_t cur = start_idx;
            for (int step = 0; step < 2000 && cur != 0xFFFFFFFFu; ++step) {
                auto it = seen.find(cur);
                if (it != seen.end()) {
                    // Found cycle from it->second .. path.size()-1!
                    string w;
                    for (int i = (int)bits.size() - 1; i >= it->second; --i) w.push_back(bits[i]);
                    int ones = (int)count(w.begin(), w.end(), '1');
                    int P = (int)w.size();
                    int fap = -1;
                    if (ones * q > p * P && verify_periodic_word(w, fap)) {
                        printf("CYCLE_FOUND k=%d D=%d P=%d W=%d density=%d/%d (%.6f) first_ap=%d word=%s\n",
                               K, D, P, ones, ones, P, (double)ones / (double)P, fap, w.c_str());
                        fflush(stdout);
                        return true;
                    }
                    return false;
                }
                seen[cur] = (int)path.size();
                path.push_back(cur);
                bits.push_back(tbl[cur].bit ? '1' : '0');
                cur = tbl[cur].parent;
            }
            return false;
        };

        auto insert_or_relax = [&](U128 st, int surp, uint32_t par, uint8_t b, uint64_t& nstates) -> int {
            if (surp < 0) return 0;
            uint64_t idx = hash128(st.lo, st.hi) & hmask;
            while (true) {
                CSlot& sl = tbl[idx];
                if ((sl.hi_meta >> 48) == 0) {
                    if (nstates >= max_states) return -1;
                    sl.lo = st.lo;
                    sl.hi_meta = make_hi_meta(st.hi, surp, true);
                    sl.parent = par;
                    sl.bit = b;
                    queue.push_back((uint32_t)idx);
                    nstates++;
                    if (surp >= trigger_surp && try_extract((uint32_t)idx)) return 99;
                    return 1;
                }
                if (sl.lo == st.lo && (sl.hi_meta & HI_MASK) == st.hi) {
                    int old_s = (int)(((sl.hi_meta >> 48) & 0x7FFF) - 1);
                    if (surp > old_s) {
                        bool was_inq = (sl.hi_meta & INQ_BIT) != 0;
                        sl.hi_meta = make_hi_meta(st.hi, surp, true);
                        sl.parent = par;
                        sl.bit = b;
                        if (!was_inq) queue.push_back((uint32_t)idx);
                        if (surp >= trigger_surp && try_extract((uint32_t)idx)) return 99;
                        return 2;
                    }
                    return 0;
                }
                idx = (idx + 1) & hmask;
            }
        };

        uint64_t nstates = 0, pops = 0;
        insert_or_relax({0, 0}, 0, 0xFFFFFFFFu, 0, nstates);
        size_t qhead = 0;
        int status = 0;
        int max_surp = 0;
        while (qhead < queue.size()) {
            uint32_t idx = queue[qhead++];
            if (qhead > (1ULL << 22) && qhead * 2 > queue.size()) {
                queue.erase(queue.begin(), queue.begin() + qhead);
                qhead = 0;
            }
            CSlot& sl = tbl[idx];
            sl.hi_meta &= ~INQ_BIT;
            U128 st{sl.lo, sl.hi_meta & HI_MASK};
            int s = (int)(((sl.hi_meta >> 48) & 0x7FFF) - 1);
            if (s > max_surp) max_surp = s;
            pops++;

            if (s - p >= 0) {
                int r = insert_or_relax(shift_left_1_and_or(st, 0, win_mask), s - p, idx, 0, nstates);
                if (r == 99) { status = 99; break; }
                if (r < 0) { status = r; break; }
            }
            if (s + q - p >= 0 && can_append_one(st)) {
                int r = insert_or_relax(shift_left_1_and_or(st, 1, win_mask), s + q - p, idx, 1, nstates);
                if (r == 99) { status = 99; break; }
                if (r < 0) { status = r; break; }
            }
        }
        double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("EXTRACT_DONE k=%d D=%d frac=%d/%d status=%d states=%llu pops=%llu max_surp=%d secs=%.3f\n",
               K, D, p, q, status, (unsigned long long)nstates, (unsigned long long)pops, max_surp, secs);
        return status == 99 ? 0 : (status == 0 ? 2 : 1);
    }
};

int main(int argc, char** argv) {
    if (argc < 6) {
        cerr << "Usage: hpc_cutoff_engine <k> <D> <p> <q> <log2_slots> [--extract-cycle [trigger_surp]]\n";
        return 2;
    }
    int k = atoi(argv[1]), D = atoi(argv[2]), p = atoi(argv[3]), q = atoi(argv[4]), l2 = atoi(argv[5]);
    CutoffChecker chk(k, D);
    if (argc >= 7 && string(argv[6]) == "--extract-cycle") {
        int trig = (argc >= 8) ? atoi(argv[7]) : 260;
        return chk.run_extract_cycle(p, q, l2, trig);
    }
    return chk.run_prove(p, q, l2);
}
