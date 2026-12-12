// SPDX-License-Identifier: Apache-2.0
// Independent 19-set reconstruction and three-fibre projection certificate.
// No binary inputs, no solver, no dependence on assertions.
// Build with g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic Projection.cpp -o projection
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <ctime>
using U = std::uint64_t;
using namespace std;
constexpr U unit(int i) { return U(1)<<i; }
constexpr U H = unit(49)-1;
int indexOf(U s) {return countr_zero(s);}
int wt(U s) {return popcount(s);}
void check(bool value) {if(!value){cerr<<"verification failed"<<endl;exit(1);}}
// Solve x+y=2z directly by integer parity in each coordinate.
int center(int a,int b) {int s=(a+b)%7;return (s+(s%2)*7)/2;}
int mid(int x,int y) {return 7*center(x/7,y/7)+center(x%7,y%7);}
// Ten-site blocks deliberately straddle horizontal rows.
struct LUT {
    U bit[5][1024];
    void set(const U values[49]){
        for(int k=0;k<5;++k){
            bit[k][0]=0;
            for(int j=1;j<1024;++j){
                int t=10*k+indexOf(j);
                bit[k][j]=bit[k][j&(j-1)]|(t<49 ? values[t] : 0);
            }
        }
    }
    U operator()(U s) const {
        return bit[0][s&1023]|bit[1][(s>>10)&1023]|bit[2][(s>>20)&1023]|
               bit[3][(s>>30)&1023]|bit[4][s>>40];
    }
    void centers(U b){
        U p[49]={};
        for(int i=0;i<49;++i)
            for(U j=b;j;j&=j-1) p[i]|=unit(mid(i,indexOf(j)));
        set(p);
    }
};
LUT mate[49];
void setup(){
    for(int c=0;c<49;++c){
        U v[49]={};
        for(int x=0;x<49;++x)for(int y=0;y<49;++y)if(mid(x,y)==c){
            v[x]|=unit(y);
        }
        for(U y:v)check(wt(y)==1);
        mate[c].set(v);
    }
}
U freeSites(U m){
    U f=0;
    for(U x=m;x;x&=x-1){
        int p=indexOf(x);
        if((mate[p](m)&m)==unit(p))f|=unit(p);
    }
    return f;
}
struct Entry{ U sites, free; };
// Generate all 19-point sets, independently of any saved masks.
// Rows are indexed by y. Opposite rows can obstruct the initial peels.
vector<U> pairedRows[15];
U affineLines[56];
vector<U> normalSets;
void prepareRows(){
    for(int x=0;x<7;++x)for(int y=0;y<7;++y){
        int p=7*y+x;
        affineLines[x]|=unit(p);
        for(int m=0;m<7;++m)affineLines[7*(m+1)+(y+49-m*x)%7]|=unit(p);
    }
    for(U s:affineLines)check(wt(s)==7);
    for(U left=0;left<128;++left)for(U right=0;right<128;++right){
        if(wt(left)>4||wt(right)>4)continue;
        bool legal=true;
        for(U i=left;i;i&=i-1)for(U j=right;j;j&=j-1){
            if(center(indexOf(i),indexOf(j))<2)legal=false;
        }
        if(legal)pairedRows[wt(left)+wt(right)].push_back(left+128*right);
    }
    for(int n=7;n<=14;++n)check(pairedRows[n].empty());
}
bool accepts(U remainder){
    while(remainder){
        U f=freeSites(remainder);
        if(!f)return false;
        remainder^=f&-f;
    }
    return true;
}
void buildNormalized(int n){
    U tested=0,capped=0;
    for(U row=0;row<128;++row){
        if((row&3)!=3 || wt(row)>4)continue;
        if(!(freeSites(row)&1) || !(freeSites(row-1)&2))continue;
        int r=n-wt(row);
        for(int a=0;a<=6;++a)for(int b=0;b<=6;++b){
            int c=r-a-b;
            if(c<0||c>6)continue;
            for(U i:pairedRows[a])for(U j:pairedRows[b])for(U k:pairedRows[c]){
                ++tested;
                // The last two rows of a pair are opposite mod 7.
                U s=row+((i%128)<<7)+((i/128)<<42)+((j%128)<<14)+((j/128)<<35)+
                    ((k%128)<<21)+((k/128)<<28);
                bool cap=true;
                for(U line:affineLines)if(wt(s&line)>4){cap=false;break;}
                if(!cap)continue;
                ++capped;
                if(accepts(s))normalSets.push_back(s);
            }
        }
    }
    cout<<"size "<<n<<" candidates "<<tested<<" capped "<<capped<<" normalized "
        <<normalSets.size()<<endl;
    if(n==20)check(normalSets.empty());
    if(n==19)check(normalSets.size()==5460);
}
vector<U> orbitOf(U s){
    vector<U> ys;
    ys.reserve(98784);
    for(int a=0;a<7;++a)for(int b=0;b<7;++b)
    for(int c=0;c<7;++c)for(int d=0;d<7;++d){
        if((a*d-b*c)%7==0)continue;
        U image=0;
        for(U t=s;t;t&=t-1){
            int x=indexOf(t)%7,y=indexOf(t)/7;
            int xx=(a*x+b*y)%7,yy=(c*x+d*y)%7;
            image|=unit(xx+7*yy);
        }
        check(wt(image)==19);
        for(int dx=0;dx<7;++dx){
            U translated=0;
            for(U t=image;t;t&=t-1){
                int v=indexOf(t);
                translated|=unit(7*(v/7)+(v%7+dx)%7);
            }
            for(int dy=0;dy<7;++dy){
                ys.push_back(((translated<<(7*dy))&H)|(translated>>(49-7*dy)));
            }
        }
    }
    check(ys.size()==98784);
    sort(ys.begin(),ys.end());
    ys.erase(unique(ys.begin(),ys.end()),ys.end());
    return ys;
}
void rebuild(vector<U>& reps, vector<U>& family){
    prepareRows();
    buildNormalized(20);
    buildNormalized(19);
    sort(normalSets.begin(),normalSets.end());
    check(adjacent_find(normalSets.begin(),normalSets.end())==normalSets.end());
    family.reserve(8742384);
    while(!normalSets.empty()){
        U b=normalSets.front();
        reps.push_back(b);
        vector<U> orbit=orbitOf(b);
        check(binary_search(orbit.begin(),orbit.end(),b));
        vector<U> todo;
        for(U v:normalSets)if(!binary_search(orbit.begin(),orbit.end(),v))todo.push_back(v);
        normalSets.swap(todo);
        family.insert(family.end(),orbit.begin(),orbit.end());
    }
    sort(family.begin(),family.end());
    check(adjacent_find(family.begin(),family.end())==family.end());
    check(family.size()==8742384 && reps.size()==89);
    cout<<"Representative count "<<reps.size()<<" expanded family "<<family.size()<<endl;
}
// Project a full putative peeling order onto the B and C coordinates.
// Since G(b,c) grows, every A point peeled so far is in G(b,c).
// Account for all of these A points without making any choice of A.
// Pool always contains the entire original A along every valid path.
U totals[39];
void project(U b,U c,U pool,U fb,U fc,int depth,U known=~U(0)) {
    check(depth<=38);
    ++totals[depth];
    check(depth<12); // A valid order must include all 38 projected deletions.
    U keep=known;
    if(known==~U(0)){
        keep=0;
        for(U t=pool;t;t&=t-1) if(!(mate[indexOf(t)](b)&c)) keep|=t&-t;
    }
    // A site already removed must belong to the current gap. Allow
    // every such site (even internally blocked ones) to be exempt.
    for(U t=fb;t;t&=t-1){
        U q=pool&(keep|~mate[indexOf(t)](c));
        if(wt(q)>=18){
            U d=b^(t&-t);
            project(d,c,q,freeSites(d),fc,depth+1);
        }
    }
    for(U t=fc;t;t&=t-1){
        U q=pool&(keep|~mate[indexOf(t)](b));
        if(wt(q)>=18){
            U d=c^(t&-t);
            project(b,d,q,fb,freeSites(d),depth+1);
        }
    }
}

int main(){
    setup();
    vector<U> reps, family;
    rebuild(reps,family);
    vector<Entry> sets;
    sets.reserve(family.size());
    for(U c:family){
        U f=freeSites(c);
        check(f!=0);
        sets.push_back({c,f});
    }
    U starts=0;
    int nr=0;
    U rawGaps=0,maxGap=0;
    for(U b:reps){
        LUT original;
        original.centers(b);
        U initial=freeSites(b);
        check(initial!=0);
        for(U first=initial;first;first&=first-1){
            int p=indexOf(first);
            U b1=b^unit(p);
            LUT after;
            after.centers(b1);
            U fb=freeSites(b1);
            for(auto v:sets){
                U c=v.sites;
                ++starts;
                U gaps=H&~original(c);
                if(first==initial && gaps){
                    ++rawGaps;
                    maxGap=max(maxGap,U(wt(gaps)));
                }
                U pool=(H&~(b&c))&(gaps|~mate[p](c));
                if(wt(pool)>=18)project(b1,c,pool,fb,v.free,1,H&~after(c));
            }
        }

        if(++nr%10==0) cout<<nr<<" representatives finished, CPU "<<double(clock())/CLOCKS_PER_SEC<<"s"<<endl;
    }
    cout<<"Initial triples (B, first site, C) "<<starts<<endl;
    check(starts==109*U(8742384));
    cout<<"Pairs with a gap "<<rawGaps<<", maximum gap size "<<maxGap<<endl;
    for(int i=1;i<=12;++i){
        cout<<"Depth "<<i<<", pools surviving "<<totals[i]<<endl;
        if(!totals[i])break;
    }
    cout<<"PASS: no projected removal order for layer sizes 18,19,19"<<endl;
    return 0;
}
