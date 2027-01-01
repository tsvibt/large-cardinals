// g++ -O3 -std=c++17 -DARITY=4 check-two-labels.cpp -o check && ./check
// Change 4 to 5 for the longer run. No solver or external library is needed.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
#ifndef ARITY
#define ARITY 4
#endif
#ifdef NDEBUG
#error Compile with assertions on
#endif
constexpr int D=ARITY;
static_assert(D>=2&&D<=5);
constexpr int P=D==5?681:D==4?129:D==3?25:5;
constexpr int S=D==5?211:D==4?65:D==3?19:5;
using Mask=bitset<P>;
using List=vector<int>;
using Tuple=array<int,D>;
vector<pair<List,List>> overlaps[D+1][D+1];
vector<Tuple> patterns;
int lookup[100000];
int indexof(Tuple a){
    int n=0;for(int x:a){assert(0<=x&&x<=2*D-2);n=10*n+x;}
    return n;
}
int code(Tuple x,Tuple y){
    assert(x.back()>y.back());
    Tuple p;
    for(int i=0;i<D;i++){
        auto j=lower_bound(x.begin(),x.end(),y[i]);
        p[i]=2*(j-x.begin())+(*j==y[i]);
    }
    int k=lookup[indexof(p)];
    assert(k>=0 && patterns[k]==p);
    return k;
}
int weight(Tuple p){
    int w=0,r=0;
    for(int i=0;i<D;i++){
        int a=(p[i]+1)/2;
        if(a>r)w|=1<<i;
        r=a;
    }
    return w;
}
void generate(Tuple p={},int i=0,int first=0){
    if(i==D){patterns.push_back(p);return;}
    for(int a=first;a<=2*D-2;a++){p[i]=a;generate(p,i+1,a+a%2);}
}
// A shape records the output slots but forgets unused input positions.
// The list before the first mark is independent of the list at each mark.
struct Shape{
    Tuple group={},slot={};
    int groups=0,initial=0,fresh=0,w;
    explicit Shape(Tuple p):w(weight(p)){
        int last=0;
        for(int i=0;i<D;i++){
            int r=(p[i]+1)/2;
            if(!r)initial++;
            if(r!=last)groups++;
            last=r;group[i]=groups;
        }
        for(int i=0;i<initial;i++)slot[i]=i;
        for(int j=groups;j>0;j--)for(int i=0;i<D;i++)if(group[i]==j){
            if(p[i]%2)slot[i]=-1;
            else slot[i]=fresh++;
        }
    }
    Tuple make(const List&base,const List&left,const List&right)const{
        Tuple a;
        for(int i=0;i<D;i++){
            if(!group[i])a[i]=left.at(slot[i]);
            else a[i]=16*base.at(group[i]-1)+(slot[i]<0?0:right.at(slot[i]));
            assert(i==0||a[i-1]<a[i]);
        }
        return a;
    }
};
vector<Shape> shapes;
Mask members[S],within_shape[S],smaller[S];
void init(){
    // Joint orders by pairs of subsets that cover a consecutive interval.
    for(int n=0;n<=2*D;n++){
        for(int a=0;a<(1<<n);a++)for(int b=0;b<(1<<n);b++){
            if((a|b)!=(1<<n)-1)continue;
            List x,y;
            for(int i=0;i<n;i++){
                if(a>>i&1)x.push_back(i+1);
                if(b>>i&1)y.push_back(i+1);
            }
            if(x.size()<=D&&y.size()<=D)overlaps[x.size()][y.size()].push_back({x,y});
        }
    }
    fill(begin(lookup),end(lookup),-1);
    generate();
    assert(patterns.size()==P);
    sort(patterns.begin(),patterns.end(),[](Tuple a,Tuple b){
        return make_pair(weight(a),a)<make_pair(weight(b),b);
    });
    map<pair<Tuple,Tuple>,int> keys;
    for(int i=0;i<P;i++){
        auto p=patterns[i];lookup[indexof(p)]=i;
        Shape x(p);
        auto k=make_pair(x.group,x.slot);
        if(!keys.count(k)){keys[k]=shapes.size();shapes.push_back(x);}
        int j=keys[k];assert(j<S&&shapes[j].w==x.w);members[j].set(i);
    }
    assert(shapes.size()==S);
    List id(D);iota(id.begin(),id.end(),1);
    Tuple src;for(int i=0;i<D;i++)src[i]=16*(i+1);
    for(int j=0;j<S;j++){
        auto& x=shapes[j];
        for(int i=0;i<P;i++){
            if(weight(patterns[i])<x.w)smaller[j].set(i);
            if(!members[j][i])continue;
            List actual;
            for(int z:patterns[i])if(z&&(actual.empty()||actual.back()!=(z+1)/2))actual.push_back((z+1)/2);
            assert(code(src,x.make(actual,id,id))==i);
        }
        for(auto&m:overlaps[x.groups][x.groups]){
            auto a=x.make(m.first,id,id),b=x.make(m.second,id,id);
            if(a.back()>b.back())within_shape[j].set(code(a,b));
        }
        assert((within_shape[j]&~smaller[j]).none());
    }
}
struct Conflict {Mask ab,ba;};
vector<Conflict> possible[S][S];
bool subset(const Mask&a,const Mask&b){return (a&~b).none();}
bool subset(const Conflict&a,const Conflict&b){
    return subset(a.ab,b.ab)&&subset(a.ba,b.ba);
}
void merge_shapes(){
    size_t total=0;
    for(int A=0;A<S;A++)for(int B=A;B<S;B++){
        auto&x=shapes[A];auto&y=shapes[B];
        auto&C=possible[A][B];
        // Choose one relative placement of the two initial lists and one
        // relative placement of the two fresh lists at every mark.
        for(auto&h:overlaps[x.initial][y.initial])for(auto&s:overlaps[x.fresh][y.fresh]){
            Conflict M;
            // For the same placement collect every possible conflict.
            for(auto&m:overlaps[x.groups][y.groups]){
                auto a=x.make(m.first,h.first,s.first),b=y.make(m.second,h.second,s.second);
                if(a.back()>b.back())M.ab.set(code(a,b));
                if(a.back()<b.back())M.ba.set(code(b,a));
            }
            // Dominated lists are unnecessary for the exclusion proof.
            if(any_of(C.begin(),C.end(),[&](auto&r){return subset(r,M);}))continue;
            C.erase(remove_if(C.begin(),C.end(),[&](auto&r){return subset(M,r);}),C.end());
            C.push_back(M);
        }
        assert(!C.empty());
        if(A!=B)for(auto&r:C)possible[B][A].push_back({r.ba,r.ab});
        total+=C.size()*(A==B?1:2);
    }
    cout<<P<<" patterns, "<<S<<" shapes, "<<total<<" minimal conflict pairs"<<endl;
}
int peak=0;
long long passes=0;
bool cover(int a,int b){
    // Label 0 has an enabled minimum-weight self pattern of shape a,
    // label 1 one of shape b. absent[i][j] is a set of forbidden bits
    // in any hypothetical rule that defeats every template pair.
    int selected[]={a,b};
    Mask absent[2][2];
    absent[0][0]=smaller[a];absent[1][1]=smaller[b];
    for(int k=1;;k++){
        bool changed=false;
        for(int i=0;i<2;i++){
            int s=selected[i],other=1-i;
            assert(subset(within_shape[s],absent[i][i]));
            for(int j=0;j<2;j++)for(int t=0;t<S;t++){
                if(subset(members[t],absent[other][j])||!subset(within_shape[t],absent[j][j]))continue;
                for(auto&z:possible[s][t]){
                    if(!subset(z.ab,absent[i][j])||!subset(z.ba,absent[j][i]))continue;
                    // Any enabled pattern other -> j of shape t would
                    // now give a solution jointly with the choice i -> i.
                    if(j==other&&t==selected[other]){
                        peak=max(peak,k);passes+=k;return true;
                    }
                    absent[other][j]|=members[t];
                    changed=true;break;
                }
            }
        }
        if(!changed)return false;
    }
}
int main(){
    init();merge_shapes();
    long long pairs=0;
    for(int a=0;a<S;a++)for(int b=0;b<S;b++){
        if(!cover(a,b)){
            cout<<"inconclusive at shapes "<<a<<","<<b<<endl;
            return 1;
        }
        pairs+=members[a].count()*members[b].count();
    }
    assert(pairs==1LL*P*P);
    cout<<pairs<<" pairs covered in "<<S*S<<" shape cases, max "<<peak<<" passes, "<<passes<<" total"<<endl;
}
