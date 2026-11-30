// Independently enumerate positive prefixes by the increasing list of one positions.
// The search checks all 3-APs ending at a candidate next occupied site.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

constexpr int limit = 63, cutoff = 27;
std::array<unsigned, limit + 1> levels{};
int peak = 0;
std::vector<int> occupied;

void visit() {
    // A node represents an occupied set with its last occupied bit just specified.
    // Try every permitted number of trailing zeros before choosing a new last bit.
    int start = occupied.back() + 1;
    for (int length = start; length <= limit; ++length) {
        int score = 7 * static_cast<int>(occupied.size()) - 2 * length;
        if (score <= 0) break;
        ++levels[length];
        peak = std::max(peak, score);
        if (length == limit) break;
        bool legal = true;
        for (int midpoint : occupied) {
            int d = length - midpoint;
            if (d <= cutoff && std::binary_search(occupied.begin(), occupied.end(), midpoint - d)) {
                legal = false;
                break;
            }
        }
        if (legal) {
            occupied.push_back(length);
            visit();
            occupied.pop_back();
        }
    }
}

int main() {
    levels[0] = 1;
    occupied.push_back(0);
    visit();
    unsigned total = 0;
    for (unsigned count : levels) total += count;
    std::cout << "Counts including empty, in increasing length:\n";
    for (int n = 0; n <= limit; ++n) std::cout << (n ? "," : "") << levels[n];
    std::cout << "\nTotal " << total << "; maximum score " << peak << "\n";
    return (levels[63] == 0 && total == 79685 && peak == 30) ? 0 : 1;
}
