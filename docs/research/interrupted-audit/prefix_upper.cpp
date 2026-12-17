// Strictly positive prefixes, allowing arbitrary word length.
// For up to 64 bits, discard histories already seen with at least this score.
// Such a visit has a superset of the new positive continuations.
// Histories only need (k-1)*D bits. Score is q*ones - p*length.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
using Mask = unsigned __int128;
struct Search {
    int k, d, p, q;
    std::array<Mask,128> forbidden{};
    int height = 0, best = 0;
    std::uint64_t nodes = 0;
    std::unordered_map<std::uint64_t,int> seen{};
    Mask keep = 0;
    void visit(Mask word, int depth, int score) {
        if (depth >= (k-1)*d && (k-1)*d <= 64) {
            auto &old = seen[std::uint64_t(word & keep)];
            if (old >= score) return;
            old = score;
        }
        if (++nodes > 500000000 || depth > 1800 || seen.size() > 7500000)
            throw std::runtime_error("resource limit, no certificate");
        best = std::max(best, score);
        height = std::max(height, depth);
        if (score > p) visit(word << 1, depth+1, score-p);
        for (int step=1; step<=d; ++step)
            if ((word & forbidden[step]) == forbidden[step]) return;
        visit((word << 1) | 1, depth+1, score+q-p);
    }
    void run() {
        if (k<3 || k>6 || d<=0 || d>127/(k-1) || p<1 || p>=q || q>1000)
            throw std::runtime_error("parameters");
        for (int i=1; i<=d; ++i)
            for (int j=1; j<k; ++j) forbidden[i] |= Mask(1) << (i*j-1);
        keep = (Mask(1) << ((k-1)*d))-1;
        visit(0,0,0);
        std::cout << k << ' ' << d << ' ' << p << ' ' << q << ' ' << nodes << ' '
                  << height << ' ' << best << std::endl;
    }
};
int main() {
    int k,d,p,q;
    while (std::cin >> k >> d >> p >> q) {
        try { Search{k,d,p,q}.run(); }
        catch (const std::exception& e) {
            std::cerr << k << ' ' << d << ' ' << e.what() << std::endl;
            return 1;
        }
    }
    return std::cin.eof() ? 0 : 1;
}
