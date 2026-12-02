// AI-assisted working document, not peer-reviewed.
// Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
// Own exhaustive Maker-Breaker 3-AP game on [0,N): Maker wins iff Maker claims a 3-AP. Both move orders.
#include <cstdio>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;
int N; vector<uint32_t> aps;
unordered_map<uint64_t,char> memo;
bool hasAP(uint32_t m){ for(uint32_t t:aps) if((m&t)==t) return true; return false; }
// returns true if Maker wins; turn: 0 = Maker to move, 1 = Breaker to move
bool solve(uint32_t mk, uint32_t br, int turn){
    uint32_t full=(1u<<N)-1; uint32_t freeb=full&~(mk|br);
    if(!freeb) return false;
    uint64_t key=((uint64_t)mk<<40)|((uint64_t)br<<8)|turn;
    auto it=memo.find(key); if(it!=memo.end()) return it->second;
    bool res;
    if(turn==0){ res=false;
        for(int i=0;i<N&&!res;i++) if(freeb>>i&1){ uint32_t nm=mk|(1u<<i); if(hasAP(nm)||solve(nm,br,1)) res=true; } }
    else { res=true;
        for(int i=0;i<N&&res;i++) if(freeb>>i&1){ if(!solve(mk,br|(1u<<i),0)) res=false; } }
    memo[key]=res; return res;
}
int main(){
    for(N=3;N<=13;N++){
        aps.clear(); for(int a=0;a<N;a++) for(int d=1;a+2*d<N;d++) aps.push_back((1u<<a)|(1u<<(a+d))|(1u<<(a+2*d)));
        memo.clear(); bool first=solve(0,0,0);
        memo.clear(); bool second=solve(0,0,1);
        printf("%d\t%d\t%d\n",N,(int)first,(int)second); fflush(stdout);
    }
}
