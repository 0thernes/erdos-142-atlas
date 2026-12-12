// Independent direct-history proof of the six-term, cutoff-11 optimum.
// Compile with a C++17 compiler and -O3. No inputs or certificates required.
// A successful run also classifies every maximizing periodic word.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
constexpr int width = 55, p = 58, q = 89, ceiling = 464;
constexpr Word mask = (Word{1} << width) - 1;
const std::string period =
    "01110111101111011100000111110111101011011110111000101111010001110111101101011110111110000";

void require(bool condition, const char* message) {
    if (!condition) {
        std::cerr << "FAIL " << message << '\n';
        std::exit(1);
    }
}
bool legal(const std::string& word, bool cyclic, int cutoff) {
    int n = int(word.size());
    for (int d=1; d<=cutoff; ++d)
        for (int i=0; i<n && (cyclic || i + 5*d < n); ++i) {
            bool all = true;
            for (int j=0; j<=5; ++j) all &= word[(i+j*d)%n] == '1';
            if (all) return false;
        }
    return true;
}
int score(const std::string& word) {
    require(word.find_first_not_of("01")==std::string::npos, "nonbinary word");
    return q*int(std::count(word.begin(),word.end(),'1')) - p*int(word.size());
}

// Bit j-1 records the letter j places before the proposed new letter.
constexpr Word pattern(int d) {
    Word s = 0;
    for (int j=1; j<=5; ++j) s |= Word{1} << (j*d-1);
    return s;
}
template<int d=1> inline bool legal_one(Word s) {
    if ((s & pattern(d)) == pattern(d)) return false;
    if constexpr (d<11) return legal_one<d+1>(s);
    return true;
}
struct State {
    int height = -1;
    int first = -1;
    int indegree = 0;
    bool loop = false;
    int depth = 0;
    int seenLoops = 0;
    int after = 0;
};
struct Edge { State* target; int next; };
std::unordered_map<Word,State> states;
std::vector<Edge> edges;
std::array<char,1024> path;
std::string witness;
std::uint64_t visits, updates, pruned, replay, loops, loose;
int best, deepest;

// Pass 1. Keep the greatest achieved nonnegative height for each raw suffix
// at a positive multiple of 89. Re-expand whenever the height increases.
void discover(Word s, int n, int h) {
    ++visits;
    require(n<int(path.size()), "depth guard");
    require(0<=h && h<=ceiling, "score outside asserted range");
    if (h>best) { best=h; witness.assign(path.data(),n); }
    if (n>deepest) deepest=n;
    if (n && n%q==0) {
        State& u=states[s];
        if (u.height>=h) { ++pruned; return; }
        u.height=h;
        ++updates;
    }
    Word next=(s<<1)&mask;
    if (legal_one(s)) {
        path[n]='1';
        discover(next|1,n+1,h+q-p);
    }
    if (h>=p) {
        path[n]='0';
        discover(next,n+1,h-p);
    }
}

// Pass 2. Check closure independently from the root and every stored
// maximum. Record every edge except separately checked self-loops.
void check_block(State* source, Word s, int i, int h) {
    ++replay;
    require(0<=h && h<=ceiling, "block score outside asserted range");
    if (i==q) {
        auto it=states.find(s);
        require(it!=states.end() && it->second.height>=h, "missing upper bound");
        State* target=&it->second;
        if (!source) return;
        if (target->height>h) ++loose;
        if (source==target) {
            require((period+period).find(std::string(path.data(),q))!=std::string::npos,
                    "unclassified maximizing self-loop");
            require(!source->loop && source->height==h,"duplicate or slack loop");
            source->loop=true;
            source->seenLoops=1;
            std::cout << "loop rotation "
                      << (period+period).find(std::string(path.data(),q))
                      << " height " << h << "\n";
            ++loops;
        } else {
            edges.push_back({target,source->first});
            source->first=int(edges.size())-1;
            ++target->indegree;
        }
        return;
    }
    Word next=(s<<1)&mask;
    if (legal_one(s)) {
        path[i]='1';
        check_block(source,next|1,i+1,h+q-p);
    }
    if (h>=p) {
        path[i]='0';
        check_block(source,next,i+1,h-p);
    }
}

int main() {
    require(int(period.size())==q && score(period)==0, "period weight");
    require(legal(period,true,11) && !legal(period,true,12), "period cutoff");
    for (int a=0; a<q; ++a) for (int b=a+1; b<q; ++b)
        require((period+period).substr(a,width)!=(period+period).substr(b,width),
                "ambiguous length-55 phase");
    states.reserve(1600000);
    discover(0,0,0);
    require(best==ceiling && score(witness)==ceiling && legal(witness,false,11),
            "sharp finite witness");
    check_block(nullptr,0,0,0);
    for (auto& item:states) check_block(&item.second,item.first,0,item.second.height);
    // Kahn's algorithm and longest-path DP after removing only self-loops.
    int longest=0, maxLoops=0, maxBefore=0, maxAfter=0;
    std::vector<State*> queue;
    for (auto& item:states) if (!item.second.indegree) queue.push_back(&item.second);
    for (std::size_t i=0; i<queue.size(); ++i) {
        State* u=queue[i];
        longest=std::max(longest,u->depth);
        maxLoops=std::max(maxLoops,u->seenLoops);
        if (u->loop) maxBefore=std::max(maxBefore,u->depth);
        maxAfter=std::max(maxAfter,u->after);
        for (int e=u->first; e!=-1; e=edges[e].next) {
            State* target=edges[e].target;
            target->depth=std::max(target->depth,u->depth+1);
            target->seenLoops=std::max(target->seenLoops,u->seenLoops+int(target->loop));
            if (u->seenLoops) target->after=std::max(target->after,u->after+1);
            if (--target->indegree==0) queue.push_back(target);
        }
    }
    std::cout << "beta_6(11) = 58/89, sharp intercept " << best << "\n"
              << "period " << period << "\nfinite witness " << witness << "\n"
              << "states " << states.size() << " updates " << updates
              << " visits " << visits << " pruned " << pruned
              << " deepest " << deepest << " replay " << replay << "\n"
              << "loose " << loose << " self-loops " << loops
              << " nonloops " << edges.size() << " sorted " << queue.size() << "\n";
    std::cout << "longest " << longest << " maxLoops " << maxLoops
              << " maxBefore " << maxBefore << " maxAfter " << maxAfter << "\n";
    require(loops==3 && queue.size()==states.size(),"wrong loops or residual directed cycle");
    require(longest==5 && maxLoops==1 && maxBefore==1 && maxAfter==2,"path classification");
    std::cout << "PASS unique maximizing periodic orbit up to translation\n";
}
