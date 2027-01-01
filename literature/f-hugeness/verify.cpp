#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U = unsigned;
void check(int n) {
    U N = 1u << n;
    vector<U> start(N), period(N), data;
    data.reserve(42ull*N);
    auto mul = [&](U x, U y) {
        if (!x) return y & (N-1);
        return data[start[x] + (y & (period[x]-1))];
    };
    auto v = [&](U x) { return x ? __builtin_ctz(x) : n; };
    auto f = [&](U x, int i) { return v(mul(x,1u<<i)); };
    bool seen[24][24][24] = {};
    int best[24][24][24] = {}; // 0 absent, otherwise minimum image + 1
    U sizeB = 1;
    for (U x=N-1; x; --x) {
        start[x] = data.size();
        data.push_back(0);
        for (U y=(x+1)%N; y; y=mul(y,x+1)) {
            assert(y>x);
            data.push_back(y);
        }
        period[x] = data.size()-start[x];
        assert(!(period[x] & (period[x]-1)));
        int a=v(x), b=f(x,a), c=f(x,b), d=f(x,c);
        sizeB += (d==n);
        if (c==n) continue;
        seen[a][b][c] = true;
        if (d==n) {
            int &p = best[a][b][c], t=f(x,c-1)+1;
            if (!p || t<p) p=t;
        }
    }
    cout << n << " B size " << sizeB << endl;
    for (int k : {4,5}) {
        int A=0, B=0, F=0;
        vector<int> h;
        auto search = [&](auto &&self, int lo)->void {
            if (int(h.size())==k) {
                ++A;
                bool capped=true, full=true;
                for (int l=2;l<k;++l) for (int j=1;j<l;++j)
                    for (int i=0;i<j;++i) {
                        int p=best[h[i]][h[j]][h[l]];
                        capped &= (p!=0);
                        full &= (l==k-1 || p<=h[l+1]);
                    }
                B+=capped;
                F+=capped && full;
                return;
            }
            for (int c=lo;c<=n-k+int(h.size());++c) {
                bool ok=true;
                for (int a:h) for (int b:h)
                    if (a<b && !seen[a][b][c]) ok=false;
                if (!ok) continue;
                h.push_back(c);
                self(self,c+1);
                h.pop_back();
            }
        };
        search(search,0);
        cout << k << " marks: " << A << " " << B << " " << F << endl;
    }
    if (n!=17) return;
    for (bool extend : {false,true}) {
        set<U> S={0,131053,14};
        if (extend) S.insert(131064);
        size_t old;
        do {
            old=S.size();
            for (U x:S) for (U y:S) S.insert(mul(x,y));
        } while (old!=S.size());
        assert(S.size()==(extend?34:28));
        set<int> levels;
        for (U x:S) {
            if (x) levels.insert(v(x));
            for (U y:S) {
                assert((mul(x,mul(x,mul(x,y)))==0)==(v(x)<=v(y)));
                assert(v(mul(x,y))==f(x,v(y)));
                for (U z:S) assert(mul(x,mul(y,z))==mul(mul(x,y),mul(x,z)));
            }
        }
        auto rows = [&](int a,int b,int c) {
            vector<U> out;
            for (U x:S) if (v(x)==a && f(x,a)==b && f(x,b)==c) out.push_back(x);
            return out;
        };
        assert(rows(0,1,4)==vector<U>{131053});
        assert(rows(0,1,16)==vector<U>{65533});
        assert(rows(0,4,16)==vector<U>{65295});
        assert(rows(1,4,16)==vector<U>{14});
        assert(mul(131053,131064)==0);
        int good=0;
        for (int a:levels) for (int b:levels) if (a<b)
        for (int c:levels) if (b<c) for (int d:levels) if (c<d) {
            if (rows(a,b,d).empty() || rows(a,c,d).empty() || rows(b,c,d).empty()) continue;
            for (U x:rows(a,b,c)) {
                bool pass=true;
                for (int t:levels) if (t<c && f(x,t)>=d) pass=false;
                if (pass) { ++good; break; }
            }
        }
        cout << S.size() << " labels, F four-sets " << good << endl;
        assert(extend ? good==0 : good>0);
    }
}
int main() { check(17); check(23); }
