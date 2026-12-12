// C++20. Direct positional enumeration, without memoization or hashing.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
constexpr std::string_view W = "01110111101111011100000111110111101011011110111000101111010001110111101101011110111110000";
constexpr std::string_view A = "111110111101111011110111100000011110111101111011110000001111011110111101111011111";
constexpr int P=89, span=55, guard=594;

void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}
int score(std::string_view s) {
    for (char c:s) check(c=='0' || c=='1', "bad bit");
    return 89*int(std::count(s.begin(),s.end(),'1')) - 58*int(s.size());
}
// Direct test at all starts, including wrap-around for the periodic lower bound.
bool contains(std::string_view w, int d, bool cyclic) {
    for (int i=0; i<int(w.size()); ++i) {
        if (!cyclic && i+5*d>=int(w.size())) break;
        int j=0;
        while (j<6 && w[(i+j*d)%w.size()]=='1') ++j;
        if (j==6) return true;
    }
    return false;
}
std::string twice = std::string(W)+std::string(W);
std::array<std::string,P> rotation, context;
std::array<int,P> need{};
void setup() {
    check(W.size()==P && score(W)==0,"period");
    check(A.size()==81 && score(A)==464,"sharpness");
    for (int d=1; d<=11; ++d) {
        check(!contains(W,d,true),"bad periodic word");
        check(!contains(A,d,false),"bad finite word");
    }
    for (int r=0; r<P; ++r) {
        rotation[r]=twice.substr(r,P);
        check(contains(rotation[r],12,false),"step-12 control");
        context[r]=rotation[r].substr(P-span);
        check(A.find(context[r])==std::string_view::npos,"extendable peak");
        for (int j=0; j<r; ++j) check(context[j]!=context[r],"duplicate context");
        for (int j=1; j<=P; ++j)
            need[r]=std::max(need[r],-score(rotation[r].substr(0,j)));
    }
}
std::uint64_t visits=0, loops=0, sites=0, peaks=0;
int maxLen=0, loss=1, limit12=0, loss12=1;
int depth=0, peak=0, front=0, back=0, plain=0;
std::string path(guard+1,' ');
std::array<int,guard+1> height{};

void visit(int n,int h,int site,bool d12) {
    ++visits;
    check(h>=0 && h<=464,"score outside enclosure");
    peak=std::max(peak,h);
    if (h==464) {
        ++peaks;
        check(path.compare(0,n,A)==0,"another peak");
    }
    if (n%P==span) {
        if (n>=span+P && h==height[n-P] &&
            path.compare(n-span,span,path,n-span-P,span)==0) {
            auto r=twice.find(path.substr(n-P,P));
            check(r<P && site==n-P,"unclassified loop");
            ++loops;
            std::cout<<"loop start="<<n-P<<" score="<<h<<" phase="<<r<<'\n';
            return;
        }
        // Mark a position where an entire rotation can be inserted while
        // preserving both the current context and nonnegative prefixes.
        for (int r=0; r<P; ++r) {
            if (h>=need[r] && path.compare(n-span,span,context[r])==0) {
                check(site<0,"two insertion sites on one reduced path");
                site=n;
                ++sites;
            }
        }
        height[n]=h;
    }
    check(n<guard,"unresolved leaf");
    depth=std::max(depth,n);
    if (site<0) plain=std::max(plain,n);
    else {
        front=std::max(front,site);
        back=std::max(back,n-site);
    }
    // A zero at a height below 58 produces a strict record drop.
    if (h<58) {
        if ((n+1)*loss>maxLen*(58-h)) {
            maxLen=n+1;
            loss=58-h;
        }
        if (d12 && (n+1)*loss12>limit12*(58-h)) {
            limit12=n+1;
            loss12=58-h;
        }
    }
    if (h>=58) {
        path[n]='0';
        visit(n+1,h-58,site,d12);
    }
    // Only progressions ending at the appended one can be new.
    for (int d=1; d<=11 && 5*d<=n; ++d) {
        if (path[n-d]=='1' && path[n-2*d]=='1' && path[n-3*d]=='1' &&
            path[n-4*d]=='1' && path[n-5*d]=='1') return;
    }
    path[n]='1';
    if (n>=60 && path[n-12]=='1' && path[n-24]=='1' && path[n-36]=='1' &&
        path[n-48]=='1' && path[n-60]=='1') d12=false;
    visit(n+1,h+31,site,d12);
}
} // namespace

int main() try {
    setup();
    visit(0,0,-1,true);
    std::cout<<"visits="<<visits<<" loops="<<loops<<" depth="<<depth
             <<" peak="<<peak<<" peaks="<<peaks<<" sites="<<sites
             <<" front="<<front<<" back="<<back<<" plain="<<plain<<'\n';
    std::cout<<"max length/loss="<<maxLen<<'/'<<loss<<" step12="<<limit12<<'/'<<loss12<<'\n';
    check(visits==144923597 && loops==8 && depth==593 && peak==464 &&
          peaks==1 && sites==8 && front==144 && back==190 && plain==593,
          "unexpected enumeration");
    return 0;
} catch (const std::exception& e) {
    std::cerr<<"FAILED "<<e.what()<<'\n';
    return 1;
}
