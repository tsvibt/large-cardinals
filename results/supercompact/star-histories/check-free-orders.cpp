// Exhaustive local tests for the two orders used in free-patterns-general.md.
// g++ -O3 -std=c++17 check-free-orders.cpp -o check && ./check 5
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions are required
#endif
constexpr int MAXD=7;
using V=array<int,MAXD>;
using Cost=array<int,3>;
using Key=array<int,5>;
struct Shape {
    string s;
    int n,groups=0;
    V base{};
    array<Key,MAXD> tag{};
    Cost c{};
    explicit Shape(string name):s(name),n(int(name.size())){
        int last=-1;
        for(int i=0;i<n;i++){
            if(s[i]=='T'){last=i;c[0]++;}
            if(s[i]!='.')groups++;
            base[i]=groups;
        }
        for(int i=last+1;i<n;i++)if(s[i]=='F')c[1]++;
        c[2]=last+1<n&&s[last+1]=='.';
        // Field 3 is replaced by the priority of this template.
        for(int i=0;i<n;i++){
            int h=0,k=0;
            for(int j=i+1;j<n;j++){h+=s[j]=='T';k+=s[j]=='F';}
            tag[i]=h?Key{h,c[1],c[2],0,-base[i]}:Key{0,k,0,0,0};
        }
    }
};
struct Letter {
    int base=0;
    bool fresh=false;
    Key key{};
    int pos=0;
    bool operator<(const Letter& b) const {
        if(base!=b.base)return base<b.base;
        if(fresh!=b.fresh)return !fresh;
        if(!fresh)return false;
        return key!=b.key?key<b.key:pos<b.pos;
    }
};
using Word=array<Letter,MAXD>;
Word build(const Shape& a,const V& m,int priority){
    Word x;
    for(int i=0;i<a.n;i++){
        int g=a.base[i];
        x[i]={g?m[g-1]:0,a.s[i]!='T',a.tag[i],i};
        x[i].key[3]=priority;
        assert(!i||x[i-1]<x[i]);
    }
    return x;
}
long long same=0,diff=0,roots=0,equalX=0,equalY=0,above=0;
void check(const Shape&a,const Shape&b,const Word&x,const Word&y,int cmp){
    if(!(y[b.n-1]<x[a.n-1]))return;
    string s(b.n,'.');
    int j=0;
    for(int i=0;i<b.n;i++){
        int start=j;
        while(j<a.n&&!(y[i]<x[j]))j++;
        if(j>start)s[i]=x[j-1]<y[i]?'F':'T';
    }
    // '.' < 'F' < 'T' in ASCII.
    int lex=0;
    for(int i=b.n-1;i>=0;i--)if(s[i]!=b.s[i]){lex=s[i]-b.s[i];break;}
    if(!cmp){same++;assert(lex<0);return;}
    diff++;
    // Compute the new cost in a left-to-right pass.
    Cost c{};
    for(char z:s){
        if(z=='T'){c[0]++;c[1]=c[2]=0;}
        if(z=='F')c[1]++;
        if(z=='.'&&c[1]==0)c[2]=1;
    }
    if(lex>0||c>b.c||c>a.c||(c==a.c&&cmp<0)){
        cerr<<"Failure "<<a.s<<" -> "<<b.s<<" gave "<<s<<" priority comparison "<<cmp<<endl;
        abort();
    }
    equalX+=c==a.c;
    equalY+=lex==0;
    above+=lex<0&&c==b.c;
}
vector<pair<V,V>> orders[MAXD+1][MAXD+1];
// Joint order types with shared marks, without duplicating unused marks.
void merge(V&x,V&y,int p,int q,int i=0,int j=0,int z=1){
    if(i==p&&j==q){orders[p][q].push_back({x,y});return;}
    if(i<p)x[i]=z;
    if(j<q)y[j]=z;
    if(i<p)merge(x,y,p,q,i+1,j,z+1);
    if(j<q){y[j]=z;merge(x,y,p,q,i,j+1,z+1);}
    if(i<p&&j<q){x[i]=y[j]=z;merge(x,y,p,q,i+1,j+1,z+1);}
}
vector<Shape> shapes;
void gen(string s,int d){
    if(!s.empty())shapes.emplace_back(s);
    if(int(s.size())<d)for(char c:string(".FT"))gen(s+c,d);
}
int main(int argc,char**argv){
    int d=argc>1?atoi(argv[1]):5;
    if(d<1||d>MAXD)return 2;
    gen("",d);
    V x{},y{};
    for(int i=0;i<=d;i++)for(int j=0;j<=d;j++)merge(x,y,i,j);
    for(auto&a:shapes)for(auto&b:shapes){
        for(auto&[p,q]:orders[a.groups][b.groups]){
            roots++;
            Word A=build(a,p,0),B=build(b,q,1);
            check(a,b,A,B,-1);
            check(b,a,B,A,1);
            if(&a==&b)check(a,b,A,build(b,q,0),0);
        }
    }
    cout<<"through arity "<<d<<", shapes "<<shapes.size()<<", ordered placements "<<roots
        <<", single-template comparisons "<<same<<", mixed comparisons "<<diff
        <<", cost equal to source "<<equalX<<", word equal to target "<<equalY
        <<", smaller word at same target cost "<<above<<endl;
}
