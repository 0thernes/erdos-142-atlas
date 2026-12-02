// SPDX-License-Identifier: Apache-2.0
// 24-Core OpenMP + x86-64 BMI2/TZCNT Inline Assembly Block-Checkpoint D-Flow Engine.
// Supports:
//   k = 3 (D <= 63):  16-byte (recent_64, blocked_64) state, 4-cycle update (format AP3BLK64)
//   k = 3 (D <= 127): 36-byte (recent_128, blocked_128) state for D = 64..127! (format AP3B128!)
//   k = 4 (D <= 31):  16-byte (recent_64, blocked_32) with hardware BMI2 `pextq` ASM (format AP4BLK64)
//   k = 5 (D <= 32):  24-byte (recent_128, blocked_32) with hardware `tzcntq` ASM (format AP5BLK64)
//   k = 6 (D <= 25):  24-byte (recent_128, blocked_32) with hardware `tzcntq` ASM (format AP6BLK64)
//
// Compile (WinLibs GCC 16.1.0):
//   g++ -O3 -std=c++20 -march=native -mbmi2 -mpopcnt -fopenmp -static -Wall -Wextra dflow_checkpoint_omp_asm.cpp -o dflow_checkpoint_omp_asm.exe
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using u128 = unsigned __int128;

static constexpr u32 QUEUED_BIT = u32{1} << 31;
static constexpr u32 SCORE_MASK = QUEUED_BIT - 1;

static inline u64 mask64(int n) {
    if (n <= 0) return 0ULL;
    if (n >= 64) return ~0ULL;
    return (u64{1} << n) - 1ULL;
}

static inline u128 mask128(int n) {
    if (n <= 0) return u128{0};
    if (n >= 128) return ~u128{0};
    return (u128{1} << n) - u128{1};
}

static inline u32 even_positions_asm(u64 w) {
#if defined(__x86_64__) && defined(__BMI2__)
    u64 out;
    u64 m = 0x5555555555555555ULL;
    __asm__("pextq %2, %1, %0" : "=r"(out) : "r"(w), "r"(m));
    return static_cast<u32>(out);
#else
    w &= 0x5555555555555555ULL;
    w = (w | (w >> 1)) & 0x3333333333333333ULL;
    w = (w | (w >> 2)) & 0x0f0f0f0f0f0f0f0fULL;
    w = (w | (w >> 4)) & 0x00ff00ff00ff00ffULL;
    w = (w | (w >> 8)) & 0x0000ffff0000ffffULL;
    return static_cast<u32>(w | (w >> 16));
#endif
}

static inline int tzcnt64_asm(u64 w) {
#if defined(__x86_64__) && defined(__BMI__)
    u64 out;
    __asm__("tzcntq %1, %0" : "=r"(out) : "r"(w));
    return static_cast<int>(out);
#else
    return std::countr_zero(w);
#endif
}

static inline u64 mix64(u64 x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline u64 mix128(u128 v) {
    return mix64(static_cast<u64>(v) ^ (static_cast<u64>(v >> 64) * 0x9e3779b97f4a7c15ULL));
}

struct Result {
    bool proved = false;
    std::string reason;
    u32 checkpoints = 0;
    u32 peak = 0;
    u64 generated = 0;
    u64 checked = 0;
    u64 leaves = 0;
    double secs = 0.0;
};

// Generic OpenMP Wavefront Checkpointed Engine parameterized by StateTraits
template <typename Traits>
class OmpEngine {
    using Key = typename Traits::Key;
    struct Slot { Key key; u32 score; };
    struct Update { Key key; u32 score; };

    Traits tr;
    int D, p, q, firstDepth, blockDepth;
    u32 scoreBudget;
    u64 visitBudget;
    std::vector<Slot> table;
    u32 count = 0;
    u32 peak = 0;
    u64 generated = 0;

    u32 findSlot(const Key& k) const {
        u32 sm = static_cast<u32>(table.size() - 1);
        u32 i = static_cast<u32>(Traits::hash(k)) & sm;
        while (table[i].score && !(table[i].key == k))
            i = (i + 1) & sm;
        return i;
    }

    void walkCollect(Key st, u32 score, int depth, std::vector<Update>& out,
                     u64& localGen, u32& localPeak, std::atomic<int>& abortCode) const {
        if ((localGen & 4095ULL) == 0 && abortCode.load(std::memory_order_relaxed)) return;
        ++localGen;
        if (score > scoreBudget) { abortCode.store(1, std::memory_order_relaxed); return; }
        if (score > localPeak) localPeak = score;
        if (depth == 0) {
            out.push_back({st, score});
            return;
        }
        int maxGap = 1 + static_cast<int>(score - 1) / p;
        for (int g = 1; g <= maxGap; ++g) {
            if (!tr.legal(st, g)) continue;
            Key nx = tr.step(st, g);
            walkCollect(nx, score + static_cast<u32>(q) - static_cast<u32>(p * g),
                        depth - 1, out, localGen, localPeak, abortCode);
            if (abortCode.load(std::memory_order_relaxed)) return;
        }
    }

    bool walkVerify(Key st, u32 score, int depth, u32 fixedPeak,
                    u64& localChk, u64& localLeaves, std::atomic<int>& failFlag) const {
        if ((localChk & 4095ULL) == 0 && failFlag.load(std::memory_order_relaxed)) return false;
        ++localChk;
        if (score > fixedPeak) { failFlag.store(1, std::memory_order_relaxed); return false; }
        if (depth == 0) {
            ++localLeaves;
            u32 j = findSlot(st);
            if (!table[j].score || (table[j].score & SCORE_MASK) < score) {
                failFlag.store(2, std::memory_order_relaxed);
                return false;
            }
            return true;
        }
        int maxGap = 1 + static_cast<int>(score - 1) / p;
        for (int g = 1; g <= maxGap; ++g) {
            if (!tr.legal(st, g)) continue;
            Key nx = tr.step(st, g);
            if (!walkVerify(nx, score + static_cast<u32>(q) - static_cast<u32>(p * g),
                            depth - 1, fixedPeak, localChk, localLeaves, failFlag))
                return false;
        }
        return true;
    }

public:
    OmpEngine(int D_, int p_, int q_, int f_, int b_, int bits_, u32 sbud, u64 vbud)
        : tr(D_), D(D_), p(p_), q(q_), firstDepth(f_), blockDepth(b_),
          scoreBudget(sbud), visitBudget(vbud), table(u64{1} << bits_) {}

    void writeCert(const std::string& path) const {
        std::ofstream out(path, std::ios::binary | std::ios::trunc);
        out.write(Traits::MAGIC, 8);
        auto w32 = [&](u32 v) { out.write(reinterpret_cast<const char*>(&v), 4); };
        w32(D); w32(p); w32(q); w32(firstDepth); w32(blockDepth); w32(peak); w32(count);
        std::vector<Slot> rows;
        rows.reserve(count);
        for (const auto& s : table) if (s.score) rows.push_back(s);
        std::sort(rows.begin(), rows.end(), [](const Slot& a, const Slot& b) {
            return Traits::less(a.key, b.key);
        });
        for (const auto& s : rows) {
            Traits::writeKey(out, s.key);
            w32(s.score & SCORE_MASK);
        }
    }

    Result run(const std::string& certPath = "") {
        auto t0 = std::chrono::steady_clock::now();
        Result res;
        int nthreads = omp_get_max_threads();
        std::atomic<int> abortCode{0};

        // Expand initial state by 2 ply (if firstDepth >= 2) to expose parallel root tasks
        std::vector<Update> initTasks;
        Key root = Traits::initial();
        u32 rootScore = static_cast<u32>(q - p);
        int remFirst = firstDepth;
        if (firstDepth >= 2) {
            u64 g0 = 0; u32 pk0 = 0;
            walkCollect(root, rootScore, 2, initTasks, g0, pk0, abortCode);
            generated += g0;
            peak = std::max(peak, pk0);
            remFirst = firstDepth - 2;
        } else {
            initTasks.push_back({root, rootScore});
        }

        std::vector<u32> wave;
        auto mergeUpdates = [&](const std::vector<std::vector<Update>>& bufs) -> bool {
            const u32 cap = static_cast<u32>((table.size() / 8) * 7);
            for (const auto& b : bufs) {
                for (const auto& u : b) {
                    u32 j = findSlot(u.key);
                    Slot& e = table[j];
                    if (!e.score) {
                        if (count >= cap) { res.reason = "checkpoint_table"; return false; }
                        ++count;
                        e = {u.key, 0};
                    }
                    if (u.score > (e.score & SCORE_MASK)) {
                        if (!(e.score & QUEUED_BIT)) wave.push_back(j);
                        e.score = u.score | QUEUED_BIT;
                    }
                }
            }
            return true;
        };

        // Wave 0: parallel initial block
        {
            std::vector<std::vector<Update>> bufs(nthreads);
            std::vector<u64> tgen(nthreads, 0);
            std::vector<u32> tpk(nthreads, 0);
            #pragma omp parallel for schedule(dynamic, 1)
            for (int i = 0; i < static_cast<int>(initTasks.size()); ++i) {
                int tid = omp_get_thread_num();
                walkCollect(initTasks[i].key, initTasks[i].score, remFirst,
                            bufs[tid], tgen[tid], tpk[tid], abortCode);
            }
            for (int t = 0; t < nthreads; ++t) {
                generated += tgen[t];
                peak = std::max(peak, tpk[t]);
            }
            if (abortCode.load()) {
                res.reason = "score_budget"; res.checkpoints = count; res.peak = peak; res.generated = generated;
                res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                return res;
            }
            if (generated > visitBudget) {
                res.reason = "visit_budget"; res.checkpoints = count; res.peak = peak; res.generated = generated;
                res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                return res;
            }
            if (!mergeUpdates(bufs)) {
                res.checkpoints = count; res.peak = peak; res.generated = generated;
                res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                return res;
            }
        }

        // Subsequent waves: parallel checkpoint block expansion (batched to bound RAM!)
        const std::size_t BATCH = 2048;
        while (!wave.empty()) {
            std::vector<u32> cur;
            cur.swap(wave);
            for (std::size_t base = 0; base < cur.size(); base += BATCH) {
                std::size_t end = std::min(base + BATCH, cur.size());
                for (std::size_t idx = base; idx < end; ++idx) table[cur[idx]].score &= SCORE_MASK;

                std::vector<std::vector<Update>> bufs(nthreads);
                std::vector<u64> tgen(nthreads, 0);
                std::vector<u32> tpk(nthreads, 0);
                #pragma omp parallel for schedule(dynamic, 4)
                for (int i = static_cast<int>(base); i < static_cast<int>(end); ++i) {
                    int tid = omp_get_thread_num();
                    const Slot& s = table[cur[i]];
                    walkCollect(s.key, s.score, blockDepth, bufs[tid], tgen[tid], tpk[tid], abortCode);
                }
                for (int t = 0; t < nthreads; ++t) {
                    generated += tgen[t];
                    peak = std::max(peak, tpk[t]);
                }
                if (abortCode.load()) {
                    res.reason = "score_budget"; res.checkpoints = count; res.peak = peak; res.generated = generated;
                    res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return res;
                }
                if (generated > visitBudget) {
                    res.reason = "visit_budget"; res.checkpoints = count; res.peak = peak; res.generated = generated;
                    res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return res;
                }
                if (!mergeUpdates(bufs)) {
                    res.checkpoints = count; res.peak = peak; res.generated = generated;
                    res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return res;
                }
            }
        }

        // Parallel read-only verification pass over initial block + EVERY stored checkpoint
        std::vector<u32> allIdx;
        allIdx.reserve(count);
        for (u32 i = 0; i < table.size(); ++i) {
            if (table[i].score & QUEUED_BIT) throw std::logic_error("pending bit after convergence");
            if (table[i].score) allIdx.push_back(i);
        }

        std::atomic<int> failFlag{0};
        u64 totalChk = 0, totalLeaves = 0;
        // Verify initial block from root
        {
            u64 c0 = 0, l0 = 0;
            if (firstDepth >= 2) {
                // Count initial 2-ply nodes + parallel verify remaining
                totalChk += 1; // root
                // Re-walk 2-ply directly to match exact single-thread count
                std::vector<Update> rootKids;
                u64 gtmp = 0; u32 pktmp = 0; std::atomic<int> ab{0};
                walkCollect(root, rootScore, 2, rootKids, gtmp, pktmp, ab);
                if (pktmp > peak) failFlag.store(1);
                totalChk += (gtmp - 1) - rootKids.size(); // intermediate ply-1 nodes
                std::vector<u64> tchk(nthreads, 0), tlv(nthreads, 0);
                #pragma omp parallel for schedule(dynamic, 1)
                for (int i = 0; i < static_cast<int>(rootKids.size()); ++i) {
                    int tid = omp_get_thread_num();
                    walkVerify(rootKids[i].key, rootKids[i].score, remFirst, peak, tchk[tid], tlv[tid], failFlag);
                }
                for (int t = 0; t < nthreads; ++t) { totalChk += tchk[t]; totalLeaves += tlv[t]; }
            } else {
                walkVerify(root, rootScore, firstDepth, peak, c0, l0, failFlag);
                totalChk += c0; totalLeaves += l0;
            }
        }
        // Verify all checkpoints in parallel
        {
            std::vector<u64> tchk(nthreads, 0), tlv(nthreads, 0);
            #pragma omp parallel for schedule(dynamic, 8)
            for (int i = 0; i < static_cast<int>(allIdx.size()); ++i) {
                int tid = omp_get_thread_num();
                const Slot& s = table[allIdx[i]];
                walkVerify(s.key, s.score, blockDepth, peak, tchk[tid], tlv[tid], failFlag);
            }
            for (int t = 0; t < nthreads; ++t) { totalChk += tchk[t]; totalLeaves += tlv[t]; }
        }
        if (failFlag.load() != 0) throw std::logic_error("verification pass failed!");

        if (!certPath.empty()) writeCert(certPath);
        res.proved = true; res.reason = "OK";
        res.checkpoints = count; res.peak = peak;
        res.generated = generated; res.checked = totalChk; res.leaves = totalLeaves;
        res.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return res;
    }
};

// --- Trait implementations ---
struct TraitsK3 {
    static constexpr const char* MAGIC = "AP3BLK64";
    struct Key {
        u64 recent, blocked;
        bool operator==(const Key& o) const { return recent == o.recent && blocked == o.blocked; }
    };
    int D; u64 rmask, bmask;
    explicit TraitsK3(int D_) : D(D_), rmask(mask64(D_ + 1)), bmask(mask64(D_)) {}
    static Key initial() { return {1ULL, 0ULL}; }
    static u64 hash(const Key& k) { return mix64(k.recent ^ (k.blocked * 0x9e3779b97f4a7c15ULL)); }
    static bool less(const Key& a, const Key& b) { return std::tie(a.recent, a.blocked) < std::tie(b.recent, b.blocked); }
    static void writeKey(std::ofstream& out, const Key& k) {
        out.write(reinterpret_cast<const char*>(&k.recent), 8);
        out.write(reinterpret_cast<const char*>(&k.blocked), 8);
    }
    bool legal(const Key& k, int g) const { return g > D || (((k.blocked >> (g - 1)) & 1ULL) == 0ULL); }
    Key step(const Key& k, int g) const {
        u64 nrec = (1ULL | (g <= D ? (k.recent << g) : 0ULL)) & rmask;
        u64 nblk = (g < D ? (k.blocked >> g) : 0ULL) | ((nrec >> 1) & bmask);
        return {nrec, nblk};
    }
};

struct TraitsK3Wide {
    static constexpr const char* MAGIC = "AP3B128!";
    struct Key {
        u64 rlo, rhi, blo, bhi;
        bool operator==(const Key& o) const { return rlo == o.rlo && rhi == o.rhi && blo == o.blo && bhi == o.bhi; }
    };
    int D; u128 rmask, bmask;
    explicit TraitsK3Wide(int D_) : D(D_), rmask(mask128(D_ + 1)), bmask(mask128(D_)) {}
    static Key initial() { return {1ULL, 0ULL, 0ULL, 0ULL}; }
    static u128 pack(u64 lo, u64 hi) { return (static_cast<u128>(hi) << 64) | static_cast<u128>(lo); }
    static u64 hash(const Key& k) {
        return mix64(k.rlo ^ (k.rhi * 0x9e3779b97f4a7c15ULL) ^ (k.blo * 0x517cc1b727220a95ULL) ^ (k.bhi * 0xbf58476d1ce4e5b9ULL));
    }
    static bool less(const Key& a, const Key& b) {
        return std::tie(a.rhi, a.rlo, a.bhi, a.blo) < std::tie(b.rhi, b.rlo, b.bhi, b.blo);
    }
    static void writeKey(std::ofstream& out, const Key& k) {
        out.write(reinterpret_cast<const char*>(&k.rlo), 8); out.write(reinterpret_cast<const char*>(&k.rhi), 8);
        out.write(reinterpret_cast<const char*>(&k.blo), 8); out.write(reinterpret_cast<const char*>(&k.bhi), 8);
    }
    bool legal(const Key& k, int g) const {
        if (g > D) return true;
        int bit = g - 1;
        return bit < 64 ? (((k.blo >> bit) & 1ULL) == 0ULL) : (((k.bhi >> (bit - 64)) & 1ULL) == 0ULL);
    }
    Key step(const Key& k, int g) const {
        u128 rec = pack(k.rlo, k.rhi), blk = pack(k.blo, k.bhi);
        u128 nrec = (u128{1} | (g <= D ? (rec << g) : u128{0})) & rmask;
        u128 nblk = (g < D ? (blk >> g) : u128{0}) | ((nrec >> 1) & bmask);
        return {static_cast<u64>(nrec), static_cast<u64>(nrec >> 64), static_cast<u64>(nblk), static_cast<u64>(nblk >> 64)};
    }
};

struct TraitsK4Wide {
    static constexpr const char* MAGIC = "AP4B128!";
    struct Key {
        u64 rlo, rhi, blocked;
        bool operator==(const Key& o) const { return rlo == o.rlo && rhi == o.rhi && blocked == o.blocked; }
    };
    int D; u128 rmask; u64 bmask;
    explicit TraitsK4Wide(int D_) : D(D_), rmask(mask128(2 * D_)), bmask(mask64(D_)) {}
    static Key initial() { return {1ULL, 0ULL, 0ULL}; }
    static u128 pack(u64 lo, u64 hi) { return (static_cast<u128>(hi) << 64) | static_cast<u128>(lo); }
    static u64 hash(const Key& k) {
        return mix64(k.rlo ^ (k.rhi * 0x9e3779b97f4a7c15ULL) ^ (k.blocked * 0x517cc1b727220a95ULL));
    }
    static bool less(const Key& a, const Key& b) { return std::tie(a.rhi, a.rlo, a.blocked) < std::tie(b.rhi, b.rlo, b.blocked); }
    static void writeKey(std::ofstream& out, const Key& k) {
        out.write(reinterpret_cast<const char*>(&k.rlo), 8);
        out.write(reinterpret_cast<const char*>(&k.rhi), 8);
        out.write(reinterpret_cast<const char*>(&k.blocked), 8);
    }
    bool legal(const Key& k, int g) const { return g > D || (((k.blocked >> (g - 1)) & 1ULL) == 0ULL); }
    Key step(const Key& k, int g) const {
        u128 rec = pack(k.rlo, k.rhi);
        u128 shifted = (g <= 2 * D && g < 128) ? (rec << g) : u128{0};
        // Even bits of 128-bit shifted via two BMI2 pextq instructions!
        u64 lo64 = static_cast<u64>(shifted), hi64 = static_cast<u64>(shifted >> 64);
        u64 ev = static_cast<u64>(even_positions_asm(lo64)) | (static_cast<u64>(even_positions_asm(hi64)) << 32);
        u64 fresh = ((lo64 & ev) >> 1) & bmask;
        u64 old = (g < D) ? (k.blocked >> g) : 0ULL;
        u128 nrec = (u128{1} | shifted) & rmask;
        return {static_cast<u64>(nrec), static_cast<u64>(nrec >> 64), old | fresh};
    }
};

struct TraitsK4 {
    static constexpr const char* MAGIC = "AP4BLK64";
    struct Key {
        u64 recent; u32 blocked;
        bool operator==(const Key& o) const { return recent == o.recent && blocked == o.blocked; }
    };
    int D; u64 rmask; u32 bmask;
    explicit TraitsK4(int D_) : D(D_), rmask(mask64(2 * D_)), bmask(static_cast<u32>(mask64(D_))) {}
    static Key initial() { return {1ULL, 0U}; }
    static u64 hash(const Key& k) { return mix64(k.recent ^ (static_cast<u64>(k.blocked) * 0x9e3779b97f4a7c15ULL)); }
    static bool less(const Key& a, const Key& b) { return std::tie(a.recent, a.blocked) < std::tie(b.recent, b.blocked); }
    static void writeKey(std::ofstream& out, const Key& k) {
        out.write(reinterpret_cast<const char*>(&k.recent), 8);
        out.write(reinterpret_cast<const char*>(&k.blocked), 4);
    }
    bool legal(const Key& k, int g) const { return g > D || (((k.blocked >> (g - 1)) & 1U) == 0U); }
    Key step(const Key& k, int g) const {
        u64 shifted = (g <= 2 * D && g < 64) ? (k.recent << g) : 0ULL;
        u32 ev = even_positions_asm(shifted);
        u32 fresh = static_cast<u32>(((shifted & static_cast<u64>(ev)) >> 1)) & bmask;
        u32 old = (g < D) ? (k.blocked >> g) : 0U;
        return {(1ULL | shifted) & rmask, old | fresh};
    }
};

template <int K>
struct TraitsK56 {
    static constexpr const char* MAGIC = (K == 5) ? "AP5BLK64" : "AP6BLK64";
    struct Key {
        u64 rlo, rhi; u32 blocked;
        bool operator==(const Key& o) const { return rlo == o.rlo && rhi == o.rhi && blocked == o.blocked; }
    };
    int D; u128 rmask; u32 bmask;
    explicit TraitsK56(int D_) : D(D_), rmask(mask128((K - 2) * D_)), bmask(static_cast<u32>(mask64(D_))) {}
    static Key initial() { return {1ULL, 0ULL, 0U}; }
    static u128 pack(u64 lo, u64 hi) { return (static_cast<u128>(hi) << 64) | static_cast<u128>(lo); }
    static u64 hash(const Key& k) { return mix64(k.rlo ^ (k.rhi * 0x9e3779b97f4a7c15ULL) ^ (static_cast<u64>(k.blocked) * 0x517cc1b727220a95ULL)); }
    static bool less(const Key& a, const Key& b) { return std::tie(a.rhi, a.rlo, a.blocked) < std::tie(b.rhi, b.rlo, b.blocked); }
    static void writeKey(std::ofstream& out, const Key& k) {
        out.write(reinterpret_cast<const char*>(&k.rlo), 8);
        out.write(reinterpret_cast<const char*>(&k.rhi), 8);
        out.write(reinterpret_cast<const char*>(&k.blocked), 4);
    }
    bool legal(const Key& k, int g) const { return g > D || (((k.blocked >> (g - 1)) & 1U) == 0U); }
    Key step(const Key& k, int g) const {
        u128 rec = pack(k.rlo, k.rhi);
        u128 shifted = (g < (K - 1) * D && g < 128) ? (rec << g) : u128{0};
        u32 fresh = 0;
        u64 cand = static_cast<u64>(shifted >> 1) & static_cast<u64>(bmask);
        while (cand) {
            int e = tzcnt64_asm(cand) + 1;
            cand &= cand - 1;
            if constexpr (K == 5) {
                if (((shifted >> (2 * e)) & 1) && ((shifted >> (3 * e)) & 1))
                    fresh |= (1U << (e - 1));
            } else {
                if (((shifted >> (2 * e)) & 1) && ((shifted >> (3 * e)) & 1) && ((shifted >> (4 * e)) & 1))
                    fresh |= (1U << (e - 1));
            }
        }
        u32 old = (g < D) ? (k.blocked >> g) : 0U;
        u128 nrec = (u128{1} | shifted) & rmask;
        return {static_cast<u64>(nrec), static_cast<u64>(nrec >> 64), old | fresh};
    }
};

int main(int argc, char** argv) {
    if (argc < 8) {
        std::fprintf(stderr, "Usage: %s k D p q firstDepth blockDepth bits [scoreBudget] [visitBudget] [certPath]\n", argv[0]);
        return 2;
    }
    int k = std::stoi(argv[1]), D = std::stoi(argv[2]), p = std::stoi(argv[3]), q = std::stoi(argv[4]);
    int first = std::stoi(argv[5]), block = std::stoi(argv[6]), bits = std::stoi(argv[7]);
    u32 sbud = (argc >= 9) ? static_cast<u32>(std::stoul(argv[8])) : 200000U;
    u64 vbud = (argc >= 10) ? static_cast<u64>(std::stoull(argv[9])) : 10000000000ULL;
    std::string cert = (argc >= 11) ? std::string(argv[10]) : "";

    Result r;
    if (k == 3 && D <= 63) r = OmpEngine<TraitsK3>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    else if (k == 3 && D <= 127) r = OmpEngine<TraitsK3Wide>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    else if (k == 4 && D <= 31) r = OmpEngine<TraitsK4>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    else if (k == 4 && D <= 63) r = OmpEngine<TraitsK4Wide>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    else if (k == 5 && D <= 32) r = OmpEngine<TraitsK56<5>>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    else if (k == 6 && D <= 25) r = OmpEngine<TraitsK56<6>>(D, p, q, first, block, bits, sbud, vbud).run(cert);
    else throw std::invalid_argument("unsupported (k, D)");

    if (r.proved) {
        std::printf("OMP_PROVED k=%d D=%d frac=%d/%d first=%d block=%d ckpt=%u peak=%u gen=%llu chk=%llu leaves=%llu secs=%.3f\n",
                    k, D, p, q, first, block, r.checkpoints, r.peak,
                    static_cast<unsigned long long>(r.generated),
                    static_cast<unsigned long long>(r.checked),
                    static_cast<unsigned long long>(r.leaves), r.secs);
        return 0;
    } else {
        std::printf("OMP_LIMIT k=%d D=%d frac=%d/%d reason=%s ckpt=%u peak=%u gen=%llu secs=%.3f\n",
                    k, D, p, q, r.reason.c_str(), r.checkpoints, r.peak,
                    static_cast<unsigned long long>(r.generated), r.secs);
        return 1;
    }
}
