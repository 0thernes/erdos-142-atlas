// SPDX-License-Identifier: Apache-2.0
// Independent ISO C++20 coordinate verifier for AP4BLOCK certificates (1 <= D <= 31).
// Tracks full 3D-bit occupancy history inside unsigned __int128 and checks every
// potential 4-AP directly from raw site ages (zero shared code with gen_cutoff27.rs).
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <tuple>
#include <vector>

using U64 = std::uint64_t;
using U32 = std::uint32_t;
using History = unsigned __int128;

struct Row {
    U64 occupied;
    U32 forbidden;
    U32 label;
};

static inline auto row_key(const Row& r) { return std::tie(r.occupied, r.forbidden); }

static U64 read_le(std::istream& in, unsigned bytes) {
    U64 value = 0;
    for (unsigned i = 0; i < bytes; ++i) {
        int c = in.get();
        if (c == std::char_traits<char>::eof()) throw std::runtime_error("truncated integer");
        value |= U64(static_cast<unsigned char>(c)) << (8 * i);
    }
    return value;
}

class Verifier {
    U32 d, p, q, initial, stride, cap;
    History historyMask;
    U64 recentMask;
    std::vector<Row> rows;

    inline bool completes(History word, U32 gap) const {
        if (gap > d) return false;
        U64 candidates = static_cast<U64>(word) & ((U64{1} << (d - gap + 1)) - 1);
        while (candidates) {
            U32 a = static_cast<U32>(__builtin_ctzll(candidates));
            candidates &= candidates - 1;
            U32 e = a + gap;
            if (((word >> (a + e)) & 1) && ((word >> (a + 2 * e)) & 1)) return true;
        }
        return false;
    }

    void check_node(History word, U32 inherited, U32 value, U32 remaining,
                    U64& visits, U64& leaves, U32& maxSeen) const {
        ++visits;
        if (value > cap) throw std::runtime_error("interior score exceeds claimed cap");
        if (value > maxSeen) maxSeen = value;
        if (remaining == 0) {
            ++leaves;
            U32 forbidden = inherited;
            for (U32 t = 1; t <= d; ++t) {
                if (completes(word, t)) forbidden |= (U32{1} << (t - 1));
            }
            Row target{static_cast<U64>(word) & recentMask, forbidden, value};
            auto it = std::lower_bound(
                rows.begin(), rows.end(), target,
                [](const Row& a, const Row& b) { return row_key(a) < row_key(b); });
            if (it == rows.end() || row_key(*it) != row_key(target) || it->label < value) {
                throw std::runtime_error("missing or underlabelled checkpoint");
            }
            return;
        }
        for (U32 g = 1; p * (g - 1) < value; ++g) {
            if (g <= d && ((inherited >> (g - 1)) & 1)) continue;
            if (completes(word, g)) continue;
            History next = (g >= 3 * d) ? History{1} : (((word << g) & historyMask) | History{1});
            U32 nextInh = (g < d) ? (inherited >> g) : 0;
            check_node(next, nextInh, value + q - p * g, remaining - 1, visits, leaves, maxSeen);
        }
    }

public:
    explicit Verifier(const char* path) {
        std::ifstream f(path, std::ios::binary | std::ios::ate);
        if (!f) throw std::runtime_error("cannot open certificate file");
        auto size = f.tellg();
        f.seekg(0);
        char magic[8];
        f.read(magic, 8);
        if (!f || std::string(magic, 8) != "AP4BLOCK") throw std::runtime_error("bad magic");
        d = static_cast<U32>(read_le(f, 4));
        p = static_cast<U32>(read_le(f, 4));
        q = static_cast<U32>(read_le(f, 4));
        initial = static_cast<U32>(read_le(f, 4));
        stride = static_cast<U32>(read_le(f, 4));
        cap = static_cast<U32>(read_le(f, 4));
        U64 n = read_le(f, 4);
        if (d < 1 || d > 31 || p < 1 || p >= q || q > 10000 || initial > 128 ||
            stride < 1 || stride > 64 || cap < q - p || cap > 100000 ||
            size != std::streamoff(36 + 16 * n)) {
            throw std::runtime_error("invalid header parameters or file length");
        }
        historyMask = (History{1} << (3 * d)) - 1;
        recentMask = (U64{1} << (2 * d)) - 1;
        rows.reserve(static_cast<std::size_t>(n));
        for (U64 i = 0; i < n; ++i) {
            Row r{read_le(f, 8), static_cast<U32>(read_le(f, 4)), static_cast<U32>(read_le(f, 4))};
            if (!(r.occupied & 1) || r.occupied > recentMask || r.forbidden >= (U32{1} << d) ||
                r.label < 1 || r.label > cap) {
                throw std::runtime_error("invalid checkpoint row");
            }
            rows.push_back(r);
        }
        const auto byKey = [](const Row& a, const Row& b) { return row_key(a) < row_key(b); };
        if (!std::is_sorted(rows.begin(), rows.end(), byKey)) std::sort(rows.begin(), rows.end(), byKey);
        for (std::size_t i = 1; i < rows.size(); ++i) {
            if (row_key(rows[i - 1]) == row_key(rows[i])) throw std::runtime_error("duplicate checkpoint");
        }
    }

    void verify(unsigned threads) const {
        U64 totalVisits = 0, totalLeaves = 0;
        U32 globalMax = 0;
        // 1. Check root block
        check_node(History{1}, 0, q - p, initial, totalVisits, totalLeaves, globalMax);

        // 2. Check all recurring checkpoint blocks (work-stealing across threads)
        std::atomic<std::size_t> nextIdx{0};
        std::atomic<bool> failed{false};
        std::string errMsg;
        std::vector<U64> tVisits(threads, 0), tLeaves(threads, 0);
        std::vector<U32> tMax(threads, 0);
        std::vector<std::thread> pool;
        pool.reserve(threads);
        for (unsigned tid = 0; tid < threads; ++tid) {
            pool.emplace_back([&, tid]() {
                U64 lv = 0, ll = 0;
                U32 lm = 0;
                try {
                    while (!failed.load(std::memory_order_relaxed)) {
                        std::size_t idx = nextIdx.fetch_add(1, std::memory_order_relaxed);
                        if (idx >= rows.size()) break;
                        const Row& r = rows[idx];
                        check_node(static_cast<History>(r.occupied), r.forbidden, r.label, stride, lv, ll, lm);
                    }
                } catch (const std::exception& e) {
                    if (!failed.exchange(true)) errMsg = e.what();
                }
                tVisits[tid] = lv;
                tLeaves[tid] = ll;
                tMax[tid] = lm;
            });
        }
        for (auto& th : pool) th.join();
        if (failed.load()) throw std::runtime_error(errMsg);

        for (unsigned tid = 0; tid < threads; ++tid) {
            totalVisits += tVisits[tid];
            totalLeaves += tLeaves[tid];
            if (tMax[tid] > globalMax) globalMax = tMax[tid];
        }
        if (globalMax != cap) throw std::runtime_error("recorded maximum not attained");
        std::printf("VERIFIED D=%u p=%u q=%u max=%u checkpoints=%zu checked=%llu leaves=%llu\n",
                    d, p, q, cap, rows.size(),
                    static_cast<unsigned long long>(totalVisits),
                    static_cast<unsigned long long>(totalLeaves));
    }
};

int main(int argc, char** argv) {
    try {
        if (argc < 2 || argc > 3) throw std::invalid_argument("usage: verify_cutoff27 cert.ap4 [threads=16]");
        unsigned threads = (argc == 3) ? static_cast<unsigned>(std::stoul(argv[2])) : 16;
        if (threads < 1) threads = 1;
        Verifier(argv[1]).verify(threads);
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "FAIL: %s\n", e.what());
        return 1;
    }
}
