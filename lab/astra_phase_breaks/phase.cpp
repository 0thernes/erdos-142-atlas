// Integer path potentials for phase breaks on the cutoff-19 binary shift.
// g++ -O3 -std=c++17 phase.cpp -o phase; phase 8/1 4/1
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Index = std::uint32_t;
constexpr Word mask = (Word{1} << 38) - 1;
constexpr Index one = Index{1} << 31;
constexpr Index marker = Index{1} << 30;
constexpr Index marker21 = Index{1} << 29;
constexpr Index index_mask = marker21 - 1;
constexpr unsigned pass_limit = 320;

bool valid_one(Word history) {
    for (unsigned d = 1; d <= 19; ++d) {
        if ((history >> (d-1)) & (history >> (2*d-1)) & 1) return false;
    }
    return true;
}

void enumerate(unsigned depth, Word history, std::vector<Word>& words) {
    if (depth == 38) {
        words.push_back(history);
        return;
    }
    enumerate(depth+1, history << 1, words);
    if (valid_one(history)) enumerate(depth+1, (history << 1) | 1, words);
}

struct Graph {
    std::vector<Index> to;
    std::vector<std::uint8_t> base, zero_slack, one_slack;
    std::size_t edge_count = 0;

    Graph() {
        std::vector<Word> words;
        words.reserve(14273328);
        enumerate(0, 0, words);
        if (words.size() >= marker21) throw std::runtime_error("state count overflows index");
        to.resize(words.size());
        std::size_t cursor = 0;
        Word previous = 0;
        for (Index u = 0; u < to.size(); ++u) {
            const auto history = words[u];
            const auto target = (history << 1) & mask;
            if (target < previous) cursor = 0;
            while (cursor < words.size() && words[cursor] < target) ++cursor;
            if (cursor == words.size() || words[cursor] != target)
                throw std::runtime_error("zero successor missing");
            to[u] = static_cast<Index>(cursor);
            ++edge_count;
            if (valid_one(history)) {
                if (cursor+1 >= words.size() || words[cursor+1] != target+1)
                    throw std::runtime_error("one successor missing");
                to[u] |= one;
                if (((history >> 26) & 1) == 0) to[u] |= marker;
                if (((history >> 20) & 1) == 0) to[u] |= marker21;
                ++edge_count;
            }
            previous = target;
        }
        std::vector<Word>().swap(words);
        if (to.size() != 14273328 || edge_count != 19925242)
            throw std::runtime_error("cutoff-19 graph size mismatch");
        base.resize(to.size(), 0);
        unsigned rounds = 0;
        for (;;) {
            bool changed = false;
            ++rounds;
            for (Index u = 0; u < to.size(); ++u) {
                const auto e = to[u], v = e & index_mask;
                int val = base[v] - 8;
                if (e & one) val = std::max(val, base[v+1]+19);
                if (val > base[u]) {
                    if (val > 240) throw std::runtime_error("base potential overflow");
                    base[u] = static_cast<std::uint8_t>(val);
                    changed = true;
                }
            }
            if (!changed) break;
            if (rounds >= pass_limit) throw std::runtime_error("base search stopped");
        }
        zero_slack.resize(to.size());
        one_slack.resize(to.size());
        for (Index u = 0; u < to.size(); ++u) {
            const auto e = to[u], v = e & index_mask;
            int z = base[u] - base[v] + 8;
            int o = (e & one) ? base[u] - base[v+1] - 19 : 0;
            if (z < 0 || z > 255 || o < 0 || o > 255)
                throw std::runtime_error("bad base inequality");
            zero_slack[u] = static_cast<std::uint8_t>(z);
            one_slack[u] = static_cast<std::uint8_t>(o);
        }
        std::cout << "graph " << to.size() << ' ' << edge_count << ' ' << rounds << ' '
                  << int(*std::max_element(base.begin(), base.end())) << std::endl;
    }

    // Coefficients of the correction to a*(27*bit-8), before preconditioning.
    struct Correction {
        int zero, one, births27, births21;
        int on_one(Index e) const {
            return one + births27*int(bool(e & marker)) + births21*int(bool(e & marker21));
        }
    };

    // A positive periodic word is returned only after adding up the actual cycle.
    bool positive_cycle(Index start, int a, int b, Correction extra, const std::vector<int>& h) const {
        std::unordered_map<Index, std::size_t> seen;
        std::string path;
        Index u = start;
        for (unsigned i = 0; i < 4096; ++i) {
            const auto inserted = seen.emplace(u, i);
            if (!inserted.second) {
                auto cycle = path.substr(inserted.first->second);
                int ones = 0, marks = 0, marks21 = 0;
                for (std::size_t j = 0; j < cycle.size(); ++j) {
                    const auto prev = (j+cycle.size()-(27%cycle.size())) % cycle.size();
                    ones += cycle[j] == '1';
                    marks += cycle[j] == '1' && cycle[prev] == '0';
                    const auto prev21 = (j+cycle.size()-(21%cycle.size())) % cycle.size();
                    marks21 += cycle[j] == '1' && cycle[prev21] == '0';
                }
                int deficit = 8*static_cast<int>(cycle.size()) - 27*ones;
                const std::int64_t zeros = static_cast<int>(cycle.size())-ones;
                if (zeros*extra.zero + std::int64_t(ones)*extra.one + std::int64_t(marks)*extra.births27
                    + std::int64_t(marks21)*extra.births21 <= std::int64_t(a)*deficit) return false;
                std::cout << "counterexample " << a << '/' << b << ' ' << cycle.size()
                          << ' ' << ones << ' ' << marks << ' ' << marks21 << ' ' << deficit << ' ' << cycle << std::endl;
                return true;
            }
            const auto e = to[u], v = e & index_mask;
            const bool use_one = (e & one) && h[v+1] - a*one_slack[u] + extra.on_one(e)
                                                 >= h[v] - a*zero_slack[u] + extra.zero;
            path.push_back(use_one ? '1' : '0');
            u = v + use_one;
        }
        return false;
    }

    void certify(int a, int b, Correction extra, const std::vector<int>& h, unsigned rounds) const {
        int min_residual = std::numeric_limits<int>::max(), maximum = 0;
        std::size_t checked = 0;
        for (Index u = 0; u < to.size(); ++u) {
            const auto e = to[u], v = e & index_mask;
            const int hu = a*base[u]+h[u];
            maximum = std::max(maximum, hu);
            for (unsigned bit = 0; bit <= unsigned(bool(e & one)); ++bit) {
                const int hv = a*base[v+bit] + h[v+bit];
                const int residual = hu-hv-a*(27*int(bit)-8)-(bit ? extra.on_one(e) : extra.zero);
                if (residual < 0) throw std::runtime_error("weighted potential violates an edge");
                min_residual = std::min(min_residual, residual);
                ++checked;
            }
        }
        if (checked != edge_count) throw std::runtime_error("edge replay incomplete");
        std::cout << "certificate " << a << '/' << b << ' ' << rounds << ' ' << checked
                  << ' ' << min_residual << ' ' << maximum << std::endl;
    }

    void search(int a, int b, bool paired) const {
        const Correction extra = paired ? Correction{6*b,-15*b,a,b} : Correction{0,0,b,0};
        std::vector<int> h(to.size(), 0);
        for (unsigned rounds = 1; rounds <= pass_limit; ++rounds) {
            bool changed = false;
            Index high = 0;
            for (Index u = 0; u < to.size(); ++u) {
                const auto e = to[u], v = e & index_mask;
                int val = h[v] - a*zero_slack[u] + extra.zero;
                if (e & one)
                    val = std::max(val, h[v+1]-a*one_slack[u]+extra.on_one(e));
                if (val > h[u]) {
                    if (val > 10000000) throw std::runtime_error("weighted height safety cap");
                    h[u] = val;
                    if (val > h[high]) high = u;
                    changed = true;
                }
            }
            if (!changed) {
                certify(a, b, extra, h, rounds);
                return;
            }
            if ((rounds % 12 == 0) && positive_cycle(high, a, b, extra, h)) return;
        }
        std::cout << "undecided " << a << '/' << b << ' ' << pass_limit << std::endl;
    }
};

int main(int argc, char** argv) {
    if (argc < 2) throw std::runtime_error("supply rational K values such as 8/1");
    const Graph graph;
    bool paired = false;
    std::cout << "mode single" << std::endl;
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--paired") {
            paired = true;
            std::cout << "mode paired" << std::endl;
            continue;
        }
        const auto sep = arg.find('/');
        if (sep == std::string::npos) throw std::runtime_error("expected numerator/denominator");
        const int a = std::stoi(arg.substr(0, sep)), b = std::stoi(arg.substr(sep+1));
        if (a < 0 || a > 10000 || b < 1 || b > 10000) throw std::runtime_error("invalid K");
        graph.search(a, b, paired);
    }
}
