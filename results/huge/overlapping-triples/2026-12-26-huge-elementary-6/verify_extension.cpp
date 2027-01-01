// Read a complete multiplication table written by extend.py on the same host.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using U = std::uint32_t;
int main(int argc, char** argv) {
    if (argc!=2) return 1;
    std::ifstream in(argv[1], std::ios::binary);
    U header[3];
    if (!in.read(reinterpret_cast<char*>(header),sizeof header)) return 2;
    auto [n,e,top]=header;
    if (n>3000 || e>=n || top>=n) return 3;
    std::vector<U> d(n), m(n*n);
    if (!in.read(reinterpret_cast<char*>(d.data()),n*sizeof(U)) ||
        !in.read(reinterpret_cast<char*>(m.data()),n*n*sizeof(U))) return 4;
    for (auto a:m) if(a>=n) return 5;
    for (U x=0;x<n;++x) {
        const U* a=m.data()+x*n;
        if (m[e*n+x]!=x || a[e]!=e || d[x]>top || (d[x]==top)!=(x==e)) return 6;
        for (U y=0;y<n;++y) {
            if ((a[a[a[y]]]==e)!=(d[x]<=d[y])) return 7;
            const U* b=m.data()+y*n;
            const U* c=m.data()+a[y]*n;
            for (U z=0;z<n;++z) {
                if (a[b[z]]!=c[a[z]]) {
                    std::cerr<<"LD failure "<<x<<" "<<y<<" "<<z<<"\n";
                    return 8;
                }
            }
        }
    }
    std::cout<<n<<" labels, "<<std::uint64_t(n)*n*n<<" LD checks passed.\n";
}
