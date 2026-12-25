#include <bit>
#include <cstdint>
#include <array>
#include <iostream>
#include <algorithm>
#include <vector>
using U=uint64_t;
constexpr int N=57;
constexpr U ALL=(U(1)<<N)-1;
constexpr int cap0[]={0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17};
std::array<int,N+1> cap;
std::array<std::vector<std::pair<U,U>>,N> remove_on_choose;
uint64_t calls=0, leaves=0, cap_prunes=0, pop_prunes=0;
U found=0;
bool dfs(U chosen,U avail,int need) {
 ++calls;
 if(need<=0){found=chosen;return true;}
 if(std::popcount(avail)<need){++pop_prunes;return false;}
 int x=std::countr_zero(avail);
 if(cap[N-x]<need){++cap_prunes;return false;}
 U bit=U(1)<<x;avail^=bit;
 U avail2=avail;
 for(auto [pre,post]:remove_on_choose[x]) if((chosen&pre)==pre)avail2&=~post;
 if(dfs(chosen|bit,avail2,need-1))return true;
 return dfs(chosen,avail,need);
}
int main(int argc,char** argv){
 int want=argc>1?std::stoi(argv[1]):29;
 if(want<1||want>N)return 2;
 for(int i=0;i<=N;i++){
  cap[i]=i;
  for(int j=1;j<=std::min(i,29);j++)cap[i]=std::min(cap[i],cap0[j]+cap[i-j]);
 }
 int edges=0;
 for(int a=0;a<N;a++)for(int d=1;a+3*d<N;d++){
  int x=a+2*d;U pre=(U(1)<<a)|(U(1)<<(a+d));U post=U(1)<<(a+3*d);
  remove_on_choose[x].push_back({pre,post});++edges;
 }
 // Translate nonempty candidate by its minimum into [0,56] with 0 included.
 bool sat=dfs(1,ALL^1,want-1);
 std::cout<<"size="<<want<<" sat="<<sat<<" calls="<<calls<<" pop_prunes="<<pop_prunes<<" cap_prunes="<<cap_prunes<<" edges="<<edges<<"\n";
 if(sat){for(int x=0;x<N;x++)if((found>>x)&1)std::cout<<x<<" ";std::cout<<"\n";}
}
