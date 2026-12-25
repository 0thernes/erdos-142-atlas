#include <bit>
#include <cstdint>
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
using U=uint64_t;
constexpr int N=57;
constexpr U ALL=(U(1)<<N)-1;
constexpr int c[]={0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17};
std::array<int,N+1> cap;
uint64_t nodes=0,prune=0;
U answer=0;
std::array<std::vector<std::pair<U,U>>,N> forbid;
bool go(U available,U selected,int need){
 ++nodes;
 if(need==0){answer=selected;return true;}
 if(std::popcount(available)<need){++prune;return false;}
 int x=63-std::countl_zero(available);
 if(cap[x+1]<need){++prune;return false;}
 available^=U(1)<<x;
 // branch EXCLUSION first; no translation normalization
 if(go(available,selected,need))return true;
 for(const auto &edge:forbid[x])if((selected&edge.first)==edge.first)available&=~edge.second;
 return go(available,selected|(U(1)<<x),need-1);
}
int main(){
 for(int n=0;n<=N;n++){cap[n]=n;for(int j=1;j<=std::min(n,29);j++)cap[n]=std::min(cap[n],c[j]+cap[n-j]);}
 for(int high=N-1;high>=3;high--)for(int d=1;high-3*d>=0;d++){
  int x=high-2*d;forbid[x].push_back({(U(1)<<high)|(U(1)<<(high-d)),U(1)<<(high-3*d)});
 }
 bool sat=go(ALL,0,29);std::cout<<"sat="<<sat<<" nodes="<<nodes<<" prunes="<<prune<<"\n";
 return sat?1:0;
}
