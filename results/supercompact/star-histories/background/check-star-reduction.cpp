// Exhaustive binary check. g++ -std=c++17 -O3 check-star-reduction.cpp -o check
// ./check 4 (n = number of marked letters, from 2 to 6). Keep assertions on.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using Bits=uint32_t;
struct Row {
    int t,p; // 0=double, 1=(p,h), 2=(h,p)
    bool operator<(Row z) const {return tie(t,p)<tie(z.t,z.p);}
    bool operator==(Row z) const {return t==z.t && p==z.p;}
};
struct Word {
    Row r; int h;
    bool operator<(Word z) const {return tie(h,r)<tie(z.h,z.r);}
    bool operator==(Word z) const {return r==z.r && h==z.h;}
};
using Board=vector<Word>;
using Ints=vector<int>;
using Triple=array<int,3>;
int id(int x,int y,int i) {
    if(!x) return y;
    return 3+13*(x-1)+(y==0?0:(y==1?3:8))+i;
}
Bits bit(int x,int y,int i=0){return Bits(1)<<id(x,y,i);}
Bits pairbit(Row x,Word y) {
    if(!x.t) return bit(0,y.r.t);
    int c=!y.r.t ? (x.p<y.h?0:x.p==y.h?1:2) :
        (x.p<y.r.p?0:x.p==y.r.p?1:x.p<y.h?2:x.p==y.h?3:4);
    return bit(x.t,y.r.t,c);
}
// Actual greedy replay. Partners index into the sorted board.
Ints play(Board &B,Bits R) {
    sort(B.begin(),B.end());
    assert(adjacent_find(B.begin(),B.end())==B.end());
    Ints centers,busy(B.size(),-1),parent(B.size());
    for(int i=0;i<(int)B.size();i++){
        auto [x,h]=B[i]; assert(x.p<h);
        int v=i;
        for(int j:centers){
            if(B[j].h>=h)break;
            if(busy[j]!=h && (R&pairbit(x,B[j]))){v=j;busy[j]=h;break;}
        }
        parent[i]=v;
        if(v==i)centers.push_back(v);
    }
    return parent;
}
bool has(const Ints &s,int a){return find(s.begin(),s.end(),a)!=s.end();}
Ints visible(const Board&B,const Ints&P,const Ints&S){
    vector<char> keep(B.size());
    Ints dates=S,out;
    for(int i=0;i<(int)B.size();i++)if(has(S,B[i].h)&&(!B[i].r.t||has(S,B[i].r.p))){
        keep[i]=keep[P[i]]=true;
        if(!has(dates,B[P[i]].h)) dates.push_back(B[P[i]].h);
    }
    for(int i=0;i<(int)B.size();i++)if(keep[i]||(keep[P[i]]&&has(dates,B[i].h)))out.push_back(i);
    return out;
}
void unique_sort(Ints&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
int rankof(const Ints&v,int a){
    auto p=lower_bound(v.begin(),v.end(),a);assert(p!=v.end()&&*p==a);return int(p-v.begin());
}
// Check adjacent deletions, or every pair of equal-size sets with FULL_CHECK.
struct Hist {Ints digits,alphabet;};
Hist hist(const Board&B,const Ints&P,const Ints&S){
    Ints K=visible(B,P,S);
    Hist H; auto &A=H.alphabet; auto &v=H.digits;
    for(int i:K){A.push_back(B[i].h);if(B[i].r.t)A.push_back(B[i].r.p);}
    unique_sort(A);
    for(int a:S)v.push_back(rankof(A,a));
    for(int i:K){
        v.push_back(B[i].r.t);
        v.push_back(B[i].r.t?rankof(A,B[i].r.p):-1);
        v.push_back(rankof(A,B[i].h));
        v.push_back(rankof(K,P[i]));
    }
    return H;
}
void agree(const Hist&H,const Hist&J,int cut){
    assert(H.digits==J.digits&&H.alphabet.size()==J.alphabet.size());
    for(size_t i=0;i<H.alphabet.size();i++)
        if(min(H.alphabet[i],J.alphabet[i])<cut)assert(H.alphabet[i]==J.alphabet[i]);
}
void check(const Board&B,const Ints&P,const Ints&E){
    int n=int(E.size());
#ifdef FULL_CHECK
    vector<Hist> H(1<<n);
    for(int m=1;m<(1<<n);m++){
        Ints S;
        for(int i=0;i<n;i++)if((m>>i)&1)S.push_back(E[i]);
        H[m]=hist(B,P,S);
        for(int l=1;l<m;l++)if(__builtin_popcount(l)==__builtin_popcount(m))
            agree(H[m],H[l],E[__builtin_ctz(l^m)]);
    }
#else
    Hist last;
    for(int i=0;i<n;i++){
        Ints S=E; S.erase(S.begin()+i);
        auto H=hist(B,P,S);
        if(i)agree(last,H,E[i-1]);
        last=move(H);
    }
#endif
}
void addstage(Board&B,const vector<Row>&rows,int date){
    for(Row x:rows)B.push_back({x,date});
}
// Construct each stage from the current permanent survivors. No trial search.
Board core(Bits R,int n,Ints &E){
    Board B;
    int clock=0;
    vector<Row> live,won;
    if(R&1u){B.push_back({{0,-1},clock++});won.push_back({0,-1});}
    else live.push_back({0,-1});
    int counts[3]={};
    while((int)E.size()<n){
        int p=clock++;
        addstage(B,live,p); addstage(B,won,p);
        vector<Row> X={{1,p},{2,p}},old=live;
        sort(old.begin(),old.end());
        auto consume=[&](Row y,int q){
            for(auto i=X.begin();i!=X.end();i++)if(R&pairbit(*i,{y,q})){
                won.push_back(*i);X.erase(i);return true;
            }
            return false;
        };
        for(Row y:old)consume(y,p);
        while(!X.empty()){
            vector<Row> pool=old;pool.insert(pool.end(),X.begin(),X.end());sort(pool.begin(),pool.end());
            bool used=false;
            for(Row y:pool){
                int q=clock;
                if(consume(y,q)){
                    B.push_back({y,q});
                    for(size_t i=0;i+1<won.size();i++)B.push_back({won[i],q});
                    ++clock;used=true;break;
                }
            }
            if(!used)break;
        }
        bool saturated=true;
        for(auto x:X){
            if(counts[x.t]<2)saturated=false;
            counts[x.t]++;live.push_back(x);
        }
        if(saturated)E.push_back(p);else assert(E.empty());
        assert(p<3*(n+5));
    }
    auto P=play(B,R);
    Board C;for(int i:visible(B,P,E))C.push_back(B[i]);
    return C;
}
void scale(Board&B,Ints&E,int f){
    for(auto &w:B){w.h=f*(w.h+1); if(w.r.t)w.r.p=f*(w.r.p+1);}
    for(int &a:E)a=f*(a+1);
}
size_t largest=0;
void run(Bits R,Bits low,Bits high,Bits first,Triple G,Triple F,int n){
    Ints E;Board B=core(R,n,E);
    scale(B,E,10);
    auto P=play(B,R);
    set<Row> needs;
    for(int i=0;i<(int)B.size();i++){
        auto x=B[i].r;
        if(P[i]==i&&F[x.t])needs.insert(x);
    }
    for(auto x:needs){
        int q=max(0,x.p)+2+2*x.t;
        B.push_back({{F[x.t],q-1},q});
    }
    P=play(B,first);
    Ints dates;
    for(auto w:B)dates.push_back(w.h);
    unique_sort(dates);
    int m=B.size();const int step=m+1;
    scale(B,E,step);
    for(int i=0;i<m;i++)if(P[i]==i&&G[B[i].r.t]){
        for(int d:dates){
            int h=step*(d+1);if(h<=B[i].h)continue;
            bool taken=false;
            for(int j=0;j<m;j++)if(P[j]==i&&B[j].h==h){taken=true;break;}
            if(!taken)B.push_back({{G[B[i].r.t],B[i].h+1+i},h});
        }
    }
    auto L=play(B,low),U=play(B,high);
    assert(L==U);
    for(int a:E)for(int b:E){
        Word w={{a==b?0:a<b?1:2,a==b?-1:min(a,b)},max(a,b)};
        assert(binary_search(B.begin(),B.end(),w));
    }
    check(B,L,E);largest=max(largest,B.size());
}
// Split all 29 bits into disjoint subcubes. Free bits have no influence on the
// construction. Equality of the two endpoint replays implies equality throughout
// each subcube by induction at the first word that could have changed its choice.
Triple trits(int x){return {x%3,(x/3)%3,x/9};}
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):4;assert(2<=n&&n<=6);
    uint64_t raw=0,count=0;
    for(int g=0;g<27;g++)for(int f=0;f<27;f++){
        auto G=trits(g),F=trits(f);if(F[2]&&G[F[2]]==1)continue;
        Bits mandatory=0,freebits=0,choices=0,fedges=0;
        for(int y=0;y<=2;y++)for(int x=0;x<=2;x++){
            bool masked=x==2&&G[y]==1;
            for(int i=0;i<(!x?1:!y?3:5);i++){
                Bits b=bit(x,y,i);
                if(x&&i==(y?4:2)){
                    if(x==G[y])mandatory|=b;
                    else if(G[y]&&x>G[y])freebits|=b;
                } else if(masked)freebits|=b;
                else if(y&&i==0){
                    if(F[x]==y){mandatory|=b;fedges|=b;}
                    else if(F[x]&&F[x]<y)freebits|=b;
                } else if(F[y]||(F[x]&&(!x||i!=(y?3:1))))freebits|=b;
                else choices|=b;
            }
        }
        assert(!(mandatory&freebits)&&!(choices&(mandatory|freebits)));
        for(Bits R=choices;;R=(R-1)&choices){
            ++count;raw+=uint64_t(1)<<__builtin_popcount(freebits);
            run(R,R|mandatory,R|mandatory|freebits,R|fedges,G,F,n);
            if(!R)break;
        }
    }
    cout<<"marks "<<n<<", subcubes "<<count<<", rules "<<raw<<", largest board tested "<<largest<<endl;
    assert(raw==(uint64_t(1)<<29));
}
