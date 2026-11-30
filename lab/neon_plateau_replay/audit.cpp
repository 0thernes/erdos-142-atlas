#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
constexpr int D=19,W=38;
constexpr uint64_t mask=(uint64_t(1)<<W)-1;
constexpr uint32_t yes=1U<<31;
std::vector<uint64_t> states;
bool allow(uint64_t state){
 for(int d=1;d<=D;d++)
  if (((state>>(d-1)) & (state>>(2*d-1)) & 1U) != 0) return false;
 return true;
}
void enumerate(int length,uint64_t state){
 if(length==W){states.push_back(state);return;}
 enumerate(length+1,state<<1);
 if(allow(state)) enumerate(length+1,(state<<1)|1);
}
int main(){
 states.reserve(15000000); enumerate(0,0);
 size_t n=states.size();std::vector<uint32_t> next(n);uint64_t edges=0;
 size_t ptr=0;uint64_t prev=0;
 for(size_t u=0;u<n;u++){
  uint64_t a=states[u], z=(a<<1)&mask;
  if(z<prev) ptr=0;
  while(ptr<n && states[ptr]<z) ++ptr;
  if(ptr==n || states[ptr]!=z) throw std::runtime_error("zero successor");
  next[u]=(uint32_t)ptr; ++edges;
  if(allow(a)){
   if(ptr+1>=n||states[ptr+1]!=z+1) throw std::runtime_error("one successor");
   next[u]|=yes; ++edges;
  }
  prev=z;
 }
 std::vector<uint64_t>().swap(states);
 // Backward weights: h[u] >= h[v] + 27*b - 8. Synchronous relaxation.
 std::vector<int16_t> h(n,0),tmp(n);
 int round=0;
 for(;;){
  ++round;size_t changes=0;
  for(size_t u=0;u<n;u++){
   uint32_t entry=next[u], z=entry&~yes;
   int val=std::max(0,int(h[z])-8);
   if(entry&yes) val=std::max(val,int(h[z+1])+19);
   if(val>30000) throw std::runtime_error("potential overflow");
   tmp[u]=(int16_t)val;changes+=h[u]!=tmp[u];
  }
  h.swap(tmp);
  if(!changes) break;
  if(round>250) throw std::runtime_error("did not converge");
 }
 for(size_t u=0;u<n;u++){
  uint32_t entry=next[u],z=entry&~yes;
  if(h[u]<h[z]-8 || ((entry&yes)&&h[u]<h[z+1]+19)) throw std::runtime_error("edge failure");
 }
 std::cout<<"all inequalities pass; V="<<n<<" E="<<edges<<" synchronous rounds="<<round<<" maximum h="<<*std::max_element(h.begin(),h.end())<<" h[0]="<<h[0]<<"\n";
}