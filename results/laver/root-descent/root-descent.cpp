// Longest square-root descents in the classical Laver tables.
// Compile with g++ -O3 -std=c++17 root-descent.cpp -o root-descent
// Run ./root-descent 20       (default 16, memory grows rapidly)
// A_n uses residues 0,...,2^n-1. Store only one period of each row.
// D[n][x] is the maximum number of moves starting at nonzero x in A_n.
// A move chooses r with r*r=x. The next table size p is the period of r.
// The next state is r mod p. Each r supplies one candidate for one x.
// The three columns restrict the INITIAL state by Q^h(x) != 0, Q(r)=r*r.
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const int limit = argc > 1 ? std::stoi(argv[1]) : 16;
    if (limit < 1 || limit > 20) {
        std::cerr << "Please choose a level from 1 to 20.\n";
        return 1;
    }
    std::vector<std::vector<int>> depth(1, std::vector<int>(1));
    std::cout << "level  size  h=0  h=1  h=2\n";
    for (int n=1; n<=limit; ++n) {
        const int size=1<<n;
        depth.emplace_back(size);
        std::vector<std::vector<int>> table(size);
        std::vector<int> square(size);
        std::array<int,3> best{};
        for (int r=size-1; r>0; --r) {
            auto& row=table[r];
            row.push_back(0);
            int b=(r+1)%size;
            while (b!=0) {
                assert(b>r);
                row.push_back(b);
                b=table[b][(r+1)%table[b].size()];
            }
            const int p=static_cast<int>(row.size());
            assert((p&(p-1))==0 && p<size);
            const int x=square[r]=row[r%p];
            if (!x) continue;
            assert(x>r && r%p!=0);
            int m=0;
            while ((1<<m)<p) ++m;
            const int candidate=1+depth[m][r%p];
            if (candidate>depth[n][x]) depth[n][x]=candidate;
            // Every nonzero square is larger than its input, so known already.
            for (int h=0,y=x; h<3 && y; ++h,y=square[y])
                if (candidate>best[h]) best[h]=candidate;
        }
        assert(best[0]==n-1);
        std::cout << n << "  " << size;
        for (int d : best) std::cout << "  " << d;
        std::cout << std::endl;
    }
}
