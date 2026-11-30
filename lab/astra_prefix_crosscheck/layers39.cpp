// Bit-by-bit positive-prefix enumeration using maximal scores at a fixed length.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>

using History = unsigned __int128;
struct HistoryHash {
    std::size_t operator()(History history) const {
        return static_cast<std::uint64_t>(history)
            ^ (static_cast<std::uint64_t>(history >> 64) * 0x9e3779b97f4a7c15ULL);
    }
};

bool permits_one(History history) {
    for (int d = 1; d <= 39; ++d) {
        if (((history >> (d - 1)) & 1) && ((history >> (2 * d - 1)) & 1)) return false;
    }
    return true;
}

int main() {
    using Layer = std::unordered_map<History, int, HistoryHash>;
    const History mask = (History(1) << 78) - 1;
    Layer current{{0, 0}};
    int maximum = 0;
    std::cout << "length\thistories\tmax_surplus_so_far\n";
    for (int length = 1; length <= 300; ++length) {
        Layer next;
        for (const auto &[history, surplus] : current) {
            for (int bit = 0; bit <= 1; ++bit) {
                int score = surplus + 13 * bit - 3;
                if (score <= 0 || (bit && !permits_one(history))) continue;
                History destination = ((history << 1) | bit) & mask;
                int &best = next[destination];
                best = std::max(best, score);
                maximum = std::max(maximum, score);
            }
        }
        std::cout << length << '\t' << next.size() << '\t' << maximum << '\n';
        // An empty layer implies every later layer is empty.
        if (next.empty()) return maximum == 85 && length == 243 ? 0 : 1;
        current.swap(next);
    }
    return 2; // A nonempty layer at the cap establishes no uniform bound.
}
