// Tight edge graph for the exact D=19 potential. Print its incoming core.
// Compile with a C++17 compiler. All transformed edge weights are 27*bit-8.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using State = std::uint64_t;
using Index = std::uint32_t;
constexpr unsigned width = 38;
constexpr State suffix_mask = (State{1} << width) - 1;
constexpr Index one_allowed = Index{1} << 31;

bool can_append_one(State state) {
    for (unsigned d = 1; d <= 19; ++d) {
        if (((state >> (d - 1)) & (state >> (2 * d - 1)) & 1) != 0)
            return false;
    }
    return true;
}

void enumerate(unsigned used, State state, std::vector<State>& words) {
    if (used == width) {
        words.push_back(state);
        return;
    }
    enumerate(used + 1, state << 1, words);
    if (can_append_one(state))
        enumerate(used + 1, (state << 1) | 1, words);
}

int main() {
    std::vector<State> words;
    words.reserve(15000000);
    enumerate(0, 0, words);
    const auto n = words.size();
    if (n >= one_allowed)
        throw std::runtime_error("state index exceeds encoding");
    std::vector<Index> successors(n);
    std::size_t cursor = 0, edges = 0;
    State previous = 0;
    for (std::size_t u = 0; u < n; ++u) {
        const auto word = words[u];
        const auto zero = (word << 1) & suffix_mask;
        if (zero < previous) cursor = 0;
        while (cursor < n && words[cursor] < zero) ++cursor;
        if (cursor == n || words[cursor] != zero)
            throw std::runtime_error("missing zero successor");
        successors[u] = static_cast<Index>(cursor);
        ++edges;
        if (can_append_one(word)) {
            if (cursor + 1 >= n || words[cursor + 1] != zero + 1)
                throw std::runtime_error("missing one successor");
            successors[u] |= one_allowed;
            ++edges;
        }
        previous = zero;
    }
    std::vector<State>().swap(words);

    std::vector<std::int16_t> height(n, 0), next_height(n);
    unsigned rounds = 0;
    for (;;) {
        bool changed = false;
        ++rounds;
        for (std::size_t u = 0; u < n; ++u) {
            const auto encoded = successors[u];
            const auto zero = encoded & ~one_allowed;
            int value = std::max(0, height[zero] - 8);
            if (encoded & one_allowed)
                value = std::max(value, height[zero + 1] + 19);
            if (value > 30000) throw std::runtime_error("potential overflow");
            next_height[u] = static_cast<std::int16_t>(value);
            changed |= height[u] != value;
        }
        height.swap(next_height);
        if (!changed) break;
        if (rounds >= 250) throw std::runtime_error("potential did not stabilize");
    }
    std::vector<std::int16_t>().swap(next_height);

    std::vector<std::uint8_t> incoming(n, 0), tight_mask(n, 0);
    std::size_t tight_edges = 0;
    for (std::size_t u = 0; u < n; ++u) {
        const auto encoded = successors[u];
        const auto zero = encoded & ~one_allowed;
        for (unsigned bit = 0; bit < 2; ++bit) {
            if (bit && !(encoded & one_allowed)) continue;
            const auto target = zero + bit;
            const int slack = height[u] - height[target] - 27 * int(bit) + 8;
            if (slack < 0) throw std::runtime_error("negative edge slack");
            if (slack == 0) {
                if (++incoming[target] > 2)
                    throw std::runtime_error("more than two predecessors");
                tight_mask[u] |= 1 << bit;
                ++tight_edges;
            }
        }
    }

    // Breadth-first removal bounds the length of a path outside the core.
    // An edge out of the surviving core always stays in the core.
    std::vector<Index> queue;
    queue.reserve(n);
    for (Index u = 0; u < n; ++u)
        if (incoming[u] == 0) queue.push_back(u);
    std::size_t first = 0;
    unsigned layers = 0;
    while (first < queue.size()) {
        const auto end = queue.size();
        ++layers;
        for (; first < end; ++first) {
            const Index u = queue[first];
            const Index zero = successors[u] & ~one_allowed;
            for (unsigned bit = 0; bit < 2; ++bit) {
                if (!(tight_mask[u] & (1 << bit))) continue;
                const auto target = zero + bit;
                if (incoming[target] == 0)
                    throw std::runtime_error("inconsistent removal degree");
                if (--incoming[target] == 0) queue.push_back(target);
            }
        }
    }
    std::cout << "summary " << n << ' ' << edges << ' ' << rounds << ' '
              << *std::max_element(height.begin(), height.end()) << ' '
              << tight_edges << ' ' << layers << ' ' << n - queue.size() << '\n';
    for (Index u = 0; u < n; ++u) {
        if (incoming[u] == 0) continue;
        std::cout << u;
        const Index zero = successors[u] & ~one_allowed;
        for (unsigned bit = 0; bit < 2; ++bit) {
            if (tight_mask[u] & (1 << bit)) {
                if (incoming[zero + bit] == 0)
                    throw std::runtime_error("edge leaving incoming core");
                std::cout << ' ' << zero + bit;
            } else {
                std::cout << " -1";
            }
        }
        std::cout << '\n';
    }
}
