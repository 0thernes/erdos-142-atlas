// replay_local.py supplies the pinned cutoff-19 graph from astra_phase_breaks.
#include "graph.hpp"

int localized_one_score(Word history, unsigned lag) {
    const int previous = history & 1;
    const int past = (history >> (lag - 1)) & 1;
    const int before_past = (history >> lag) & 1;
    // Reindex the forward interaction so the full score depends only on history.
    return previous * (1-past) - past * before_past;
}

int main() {
    Graph graph;
    const auto n = graph.to.size();
    // Only the transition table and membership of each history are needed below.
    std::vector<std::uint8_t>().swap(graph.base);
    std::vector<std::uint8_t>().swap(graph.zero_slack);
    std::vector<std::uint8_t>().swap(graph.one_slack);
    std::vector<Word> words;
    words.reserve(n);
    enumerate(0, 0, words);
    if (words.size() != n) throw std::runtime_error("history count changed");

    constexpr int zero_score = -1152;
    std::vector<std::int16_t> one_score(n, 0);
    for (Index u = 0; u < n; ++u) {
        if (!(graph.to[u] & one)) continue;
        const Word history = words[u];
        const int born21 = 1 - int((history >> 20) & 1);
        const int born27 = 1 - int((history >> 26) & 1);
        const int score = 3873 + zero_score + 19*born21 + 161*born27
                          + 6*localized_one_score(history,27) + 12*localized_one_score(history,21);
        one_score[u] = static_cast<std::int16_t>(score);
    }
    std::vector<Word>().swap(words);

    std::vector<int> height(n,0);
    unsigned rounds = 0;
    for (;;) {
        bool changed = false;
        ++rounds;
        for (Index u = 0; u < n; ++u) {
            const Index encoded = graph.to[u], zero_target = encoded & index_mask;
            int value = height[zero_target] + zero_score;
            if (encoded & one)
                value = std::max(value, height[zero_target+1] + one_score[u]);
            if (value > height[u]) {
                if (value > 1000000) throw std::runtime_error("height exceeded safety bound");
                height[u] = value;
                changed = true;
            }
        }
        if (!changed) break;
        if (rounds >= 700) throw std::runtime_error("potential failed to stabilize");
    }
    int min_residual = std::numeric_limits<int>::max();
    std::size_t edges = 0;
    for (Index u = 0; u < n; ++u) {
        const Index encoded = graph.to[u], zero_target = encoded & index_mask;
        for (unsigned bit = 0; bit <= unsigned(bool(encoded & one)); ++bit) {
            const int score = bit ? one_score[u] : zero_score;
            const int residual = height[u] - height[zero_target+bit] - score;
            if (residual < 0) throw std::runtime_error("negative integer edge residual");
            min_residual = std::min(min_residual,residual);
            ++edges;
        }
    }
    if (edges != graph.edge_count) throw std::runtime_error("edge check incomplete");
    std::cout << "certificate " << rounds << ' ' << n << ' ' << edges << ' '
              << min_residual << ' ' << *std::max_element(height.begin(),height.end()) << '\n';
}
