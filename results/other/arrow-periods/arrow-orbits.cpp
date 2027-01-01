// g++ -std=c++17 -O3 arrow-orbits.cpp -o arrows && ./arrows 15
// Default through n=12. Argument 15 also computes the longer runs.
// Bit j in row i means i -> j. Indices start at zero.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#include <cassert>
using namespace std;
using Word = uint32_t;
using Time = uint64_t;

struct Graph {
    int n;
    Word row[15] = {};
    explicit Graph(int size) : n(size) {
        for (int i=0; i<n; ++i) row[i]=(1u<<n)-(2u<<i);
    }
    void step() {
        Word trans[15]={}, upper[15];
        for(int i=0;i<n;++i) {
            upper[i]=row[i] & (~0u<<i);
            for(Word x=row[i];x;x&=x-1) trans[__builtin_ctz(x)] |= 1u<<i;
        }
        for(int i=0;i<n;++i) {
            Word hits=0;
            for(Word x=row[i];x;x&=x-1) hits |= upper[__builtin_ctz(x)];
            row[i] = trans[i]^hits;
        }
    }
    void advance(Time steps) {while(steps--) step();}
    bool operator==(const Graph& g) const {
        if(n!=g.n) return false;
        for(int i=n-1;i>=0;--i) if(row[i]!=g.row[i]) return false;
        return true;
    }
    Word border() const {
        Word b=row[n-1];
        for(int i=0;i<n-1;++i) b=(b<<1) | (row[i]>>(n-1));
        return b;
    }
    void set_border(Word b) {
        for(int i=n-2;i>=0;--i) {
            row[i]=(row[i]&((1u<<(n-1))-1)) | ((b&1u)<<(n-1));
            b>>=1;
        }
        row[n-1]=b;
    }
    bool twins() const {
        if(n<2 || row[n-1]!=row[n-2]) return false;
        for(int i=0;i<n;++i)
            if(((row[i]>>(n-2))^(row[i]>>(n-1)))&1) return false;
        return true;
    }
};

// Test each divisor of the known period on an entire cycle.
Time least_period(const vector<Word>& w,Word mask) {
    const Time p=w.size();
    for(Time d=1;d<p;++d) if(p%d==0) {
        Time i=d;
        while(i<p && !((w[i]^w[i-d])&mask)) ++i;
        if(i==p) return d;
    }
    return p;
}

// At cycle entry of the smaller square, try every possible new border.
// Count starting borders by the cycle length of the return map.
void basins(const Graph& phase, Time stride) {
    const int count=1<<(2*phase.n-1);
    vector<int> next(count), label(count);
    for(int i=0;i<count;++i) {
        Graph g=phase;
        g.set_border(i);
        assert(g.border()==Word(i));
        g.advance(stride);
        next[i]=int(g.border());
    }
    map<int,int> cycles, population;
    for(int i=0;i<count;++i) if(!label[i]) {
        int v=i, depth=0;
        while(!label[v]) {
            label[v]=-(++depth);
            v=next[v];
        }
        int length=label[v];
        if(length<0) {
            length=depth+1+length;
            ++cycles[length];
        }
        for(v=i;label[v]<0;v=next[v]) {
            label[v]=length;
            ++population[length];
        }
    }
    for(auto [length,num]:cycles)
        cout<<"  return length "<<length<<", cycles "<<num<<", basin "<<population[length]<<"/"<<count<<'\n';
    cout.flush();
}

int main(int argc,char**argv) {
    const int stop=argc>1?atoi(argv[1]):12;
    if(stop<1 || stop>15) return 1;
    if(stop>=6) {
        Graph perturb(6);
        perturb.row[2]^=1u<<5;
        // Use the full graph as a key for a direct check.
        map<vector<Word>, int> states;
        for(int t=0;;++t) {
            vector<Word> key(perturb.row,perturb.row+6);
            auto [it,fresh]=states.emplace(key,t);
            if(!fresh) {
                cout<<"delete 2 -> 5, n=6: preperiod "<<it->second
                    <<", period "<<t-it->second<<'\n';
                break;
            }
            perturb.step();
        }
    }
    Time mu=0,period=1;
    cout<<"n  preperiod  period  ratio  first-row  first-to-last  isolated  twins\n";
    for(int n=1;n<=stop;++n) {
        Graph g(n);
        g.advance(mu);
        Graph phase=g;
        // Sample once per old cycle. At these times only the border can differ.
        map<Word,Time> seen;
        Time t=mu;
        while(seen.emplace(g.border(),t).second) {
            g.advance(period);
            t+=period;
        }
        Time first=seen.at(g.border()), p=t-first;
        // The exact preperiod lies in the last unsampled interval.
        Time k=(first==mu?mu:first-period);
        Graph a(n);
        a.advance(k);
        Graph b=a;
        b.advance(p);
        while(!(a==b)) {
            assert(k<first);
            a.step(); b.step(); ++k;
        }
        Graph entry=a;
        vector<Word> word(p);
        for(Time j=0;j<p;++j) {
            word[j]=a.row[0];
            a.step();
        }
        assert(a==entry);
        cout<<n<<"  "<<k<<"  "<<p<<"  "<<p/period<<"  "
            <<least_period(word,~0u)<<"  "<<least_period(word,1u<<(n-1))<<"  "
            <<(entry.border()==0)<<"  "<<entry.twins()<<endl;
        if(n>=5 && n<=9) basins(phase,period);
        mu=k; period=p;
    }
}
