// Independent brute-force controls against the graph subroutine.
// Compile with g++ -O3 -std=c++17 -mpopcnt cross_control.cpp -o cross_control
#define main run_cross_scan
#include "cross.cpp"
#undef main

// Enumerate all k-subsets without using cyclic gap, short triplets, or the
// forced-union filters of the main checker.
template<int K,int D>
bool brute(const Table& left,const Table& right,int start=0,int need=K,Mask seen=0) {
    if(!need) return countBits(seen)<=D;
    for(int j=start; j<=25-need; j++)
        if(brute<K,D>(left,right,j+1,need-1,seen|(left[j]&right[j]))) return true;
    return false;
}

uint32_t state=12345678;
uint32_t nextValue() {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

template<int K,int D>
void controls() {
    Table left{}, right{};
    int positives=0, negatives=0;
    for(int test=0; test<32; test++) {
        for(int i=0;i<25;i++) {
            left[i]=nextValue()&universe;
            right[i]=nextValue()&universe;
        }
        if(test%2==0) {
            // Plant K cyclically spaced rows with exactly D columns in their
            // union. Every remaining row has more than D necessary columns.
            Mask good[25]={};
            for(int j=0; j<K; j++) good[(test+25*j/K)%25]=1;
            for(int i=0;i<25;i++) {
                left[i]=universe;
                right[i]=good[i] ? bit(D)-1 : universe;
            }
            if(test%4==2) {
                // Destroy one planted row; the other K-1 are insufficient.
                right[test%25]|=bit(D);
            }
        } else if(test%4==1) {
            // Sparse random graph.
            for(int i=0;i<25;i++) left[i]&=nextValue();
        }
        bool possible=brute<K,D>(left,right);
        check(possible==scan<K,D>(left,right));
        if(test%2==0) check(possible==(test%4==0));
        if(possible) positives++;
        else negatives++;
    }
    cout << "controls K=" << K << " D=" << D << " feasible " << positives
         << " infeasible " << negatives << endl;
}

int main() {
    controls<9,11>();
    controls<8,10>();
    controls<7,9>();
    controls<9,10>();
}
