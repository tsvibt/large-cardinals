// Independent verification for the five-mark example. C++17, -O3.
// Optional: use -fopenmp and OMP_NUM_THREADS=4. Keep assertions enabled.
#ifdef NDEBUG
#error "Run this checker without -DNDEBUG"
#endif
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using namespace std;
constexpr int N = 1 << 17;
int level(int x) {
    if (x == 0) return 17;
    return __builtin_ctz(x);
}

// In this checker classical row storage starts at column 1 and ends at 0,
// represented in storage by the positive integer 2^s.
struct Laver {
    int size;
    vector<vector<int>> rows;
    explicit Laver(int s) : size(1 << s), rows(size) {
        for (int x = 1; x <= size; ++x) rows[0].push_back(x);
        for (int x = size - 1; x >= 1; --x) {
            int y = x + 1;
            while (y < size) {
                assert(y > x);
                rows[x].push_back(y);
                const auto &b = rows[y];
                y = b[x % b.size()];
            }
            rows[x].push_back(size);
            int p = rows[x].size();
            assert(p <= size / 2 && !(p & (p - 1)));
        }
    }
    int operator()(int x, int y) const {
        const auto &v = rows[x];
        return v[(y + v.size() - 1) % v.size()] % size;
    }
};

// Additional checks for the exact-intersection and initial-cut conventions
// of the earlier tree hierarchy. These are independent of the P example.
void check_old_conventions(int s) {
    Laver A(s);
    vector<unsigned> hit(A.size);
    vector<array<int,17>> action(A.size);
    for (int a = 0; a < A.size; ++a) {
        int r = __builtin_ctz((unsigned)A.rows[a].size());
        for (int i = 0; i < r; ++i) {
            int j = level(A(a, 1 << i));
            assert(j < s && (i == 0 || j > action[a][i - 1]));
            action[a][i] = j;
            hit[a] |= 1u << j;
        }
    }
    for (int a = 1; a < A.size; ++a) {
        int p = A.rows[a].size();
        for (int b = 0; b < p; ++b) {
            unsigned image = 0, bits = hit[b] & (p - 1);
            while (bits) {
                image |= 1u << action[a][__builtin_ctz(bits)];
                bits &= bits - 1;
            }
            assert((hit[a] & hit[A(a, b)]) == image);
            if (hit[a] == unsigned(p - 1))
                assert(A(a, b) == (b ? A.size - p + b : 0));
        }
    }
}

int main() {
    for (int s = 1; s <= 17; ++s) check_old_conventions(s);
    cout << "Classical cut and exact-intersection checks through 17 passed." << endl;
    Laver mul(17);
    int candidates = 0;
    for (int a = 1; a < N; ++a)
        if (level(a) == 2 && level(mul(a, 4)) == 4 && level(mul(a, 16)) == 16)
            ++candidates;
    assert(candidates == 0);
    cout << "No classical row realizes 2 -> 4 -> 16." << endl;
    // Recover the special row on its needed inputs from two generator images.
    map<int, int> J{{25, N - 19}, {2, 14}};
    size_t old;
    do {
        old = J.size();
        for (auto [x, y] : J) for (auto [s, t] : J) {
            int v = mul(y, t);
            auto result = J.emplace(mul(x, s) % 32, v);
            assert(result.first->second == v);
        }
    } while (old != J.size());
    assert(J.size() == 28);
    for (auto [x, y] : J)
        assert(y == mul(12, x) % (N / 2) + (N / 2) * (x >> 4));

    // Give the new element a fresh name, N, and verify it never collides
    // with the old 12. Removing this distinction then gives the row edit.
    auto op = [&](int x, int y) {
        if (x == 0) return y;
        if (x == N) return J.at(y == N ? 12 : y % 32);
        return mul(x, y == N ? 12 : y);
    };
    set<int> S{0, N - 30, N - 7, N};
    do {
        old = S.size();
        for (int x : S) for (int y : S) S.insert(op(x, y));
    } while (old != S.size());
    assert(S.size() == 2932 && !S.count(12));
    vector<int> w(S.begin(), S.end());
    int n = w.size();
    vector<int> loc(N + 1, -1);
    auto lv = [&](int x) { return x == N ? 2 : level(x); };
    vector<vector<uint16_t>> P(n, vector<uint16_t>(n));
    set<array<int, 3>> triples;
    set<unsigned> masks;
    set<int> levels;
    for (int i = 0; i < n; i++) loc[w[i]] = i;
    for (int i = 0; i < n; i++) {
        unsigned mask = 0;
        int x = w[i];
        levels.insert(lv(x));
        assert(op(x, 0) == 0 && op(0, x) == x);
        triples.insert({lv(x), lv(op(x, x)), lv(op(x, op(x, x)))});
        for (int j = 0; j < n; j++) {
            int y = w[j], u = op(x, y);
            mask |= 1u << lv(u);
            assert(loc[u] >= 0);
            P[i][j] = loc[u];
            assert((op(x, op(x, u)) == 0) == (lv(x) <= lv(y)));
        }
        masks.insert(mask);
    }
    assert(levels.size() == 18 && masks.size() == 906);
    int count = 0;
    for (int p : {0, 1, 2}) for (int q : {1, 2, 4}) for (int r : {2, 4, 16})
        if (p < q && q < r) {
            assert(triples.count({p, q, r}));
            count++;
        }
    assert(count == 10);
    cout << n << " elements, " << masks.size() << " masks, "
         << count << " marked triples" << endl;
    long long errors = 0;
    #pragma omp parallel for reduction(+:errors) schedule(dynamic)
    for (int i = 0; i < n; i++) {
        const uint16_t *X = P[i].data();
        for (int j = 0; j < n; j++) {
            const uint16_t *Y = P[j].data(), *Z = P[X[j]].data();
            int errs = 0;
            for (int k = 0; k < n; k++) errs += X[Y[k]] != Z[X[k]];
            errors += errs;
        }
    }
    cout << 1LL * n * n * n << " LD checks, " << errors << " failures" << endl;
    assert(!errors);
}
