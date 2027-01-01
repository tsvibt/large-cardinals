// Independent finite check of the counterexample. C++17.
// A mask's bit 0 is the leftmost position. For each left argument, scan
// every possible answer and index the smallest one per output and first loss.
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using namespace std;
constexpr int M=65536, H=278, X=55040;

int filter(int a, int b) {
    int y=0;
    for(int i=0; i<16; ++i) {
        if (a & (1<<i)) {
            if (b&1) y |= 1<<i;
            b >>= 1;
        }
    }
    return y;
}
int low(int v) { return v & (-v); } // 0 represents no loss
void check(bool b) { if (!b) throw logic_error("counterexample check failed"); }
int main() {
    set<int> board={H};
    map<int,map<pair<int,int>,int>> lookup;
    vector<int> sizes;
    for(;;) {
        sizes.push_back(int(board.size()));
        set<int> next=board;
        for (int a: board) {
            auto &answers=lookup[a];
            if(answers.empty()) {
                for (int c=0; c<M; ++c)
                    answers.emplace(make_pair(filter(c,a),low((M-1)^c)),c);
            }
            for (int b: board) {
                int goal=filter(a,b);
                int loss=low(a^goal);
                int c=answers.at({goal,loss});
                if(a==257 && b==2) c=X;
                check(filter(c,a)==goal);
                check(low((M-1)^c)==loss);
                next.insert(c);
            }
        }
        if (board==next) break;
        board.swap(next);
    }
    check(sizes==vector<int>({1,2,4,11,30,64,117,155,365,413,459,469}));
    check(board.count(X));
    for (int c=0; c<M; ++c)
        check(filter(c,1<<10)!=(1<<14) || filter(c,1<<12)!=(1<<15));
    for(int mask:board) cout<<mask<<'\n';
}
