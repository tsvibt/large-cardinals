# Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the
# direction of Tsvi Benson-Tilsen. Not peer reviewed. Status: draft.
"""Finite checks for README.md in this folder. Python 3 standard library only.

1. Blocks with nondecreasing lengths (Theorem 2): all laws, the order, and the delayed stopping.
2. Trimmed rows (Theorem 5): one triple in a subalgebra of the classical table of size 2^17.
3. The open reading of section 6 occurs for single pairs of rows in the table of size 2^7.
4. Readings just below a mark when all marks involved are at distance at least 2 (sizes 2^7 to 2^12).
   Part 4 was added after two readers had read the note and parts 1 to 3.
"""
from functools import lru_cache
import time

def laver_mul(n):
    """Product on residues 0..2^n-1, 0 the identity, computed row by row with periods."""
    N = 1 << n
    rows = {0: None}
    def period_row(i):
        # row i: list of values at 1..period, last value 0
        stack = [i]
        while stack:
            a = stack[-1]
            if a in rows:
                stack.pop(); continue
            x = (a + 1) % N
            vals = [x]
            need = None
            while vals[-1] != 0:
                b = vals[-1]
                if b not in rows:
                    need = b; break
                r = rows[b]
                vals.append(r[(x - 1) % len(r)] if x else 0)
            if need is not None:
                stack.append(need)
            else:
                rows[a] = vals; stack.pop()
        return rows[i]
    def mul(a, b):
        if a == 0: return b
        if b == 0: return 0
        r = period_row(a)
        return r[(b - 1) % len(r)]
    return mul

def val(x, n):
    return n if x == 0 else (x & -x).bit_length() - 1

def closure(mul, gens):
    seen = set(gens); todo = list(seen)
    while todo:
        x = todo.pop()
        for y in list(seen):
            for z in (mul(x, y), mul(y, x)):
                if z not in seen:
                    seen.add(z); todo.append(z)
    return sorted(seen)

def check_laws(H, mul, e, level):
    for x in H:
        assert mul(e, x) == x and mul(x, e) == e
    T = {(x, y): mul(x, y) for x in H for y in H}
    for x in H:
        for y in H:
            xy = T[x, y]
            assert (T[x, T[x, xy]] == e) == (level(x) <= level(y))
            for z in H:
                assert T[x, T[y, z]] == T[xy, T[x, z]]

def blocks(n, drop, lengths, marks):
    """Base: classical table minus `drop`; old level i gets lengths[i] copies."""
    mul = laver_mul(n); N = 1 << n
    base = [x for x in range(N) if x not in drop]
    lev = sorted({val(x, n) for x in base if x}); assert lev == list(range(n))
    assert all(p <= q for p, q in zip(lengths, lengths[1:]))
    M = max(lengths); TOP = n * M
    S = [i * M + r for i in range(n) for r in range(lengths[i])] + [TOP]
    root = [(N - (1 << i)) % N for i in range(n)] + [0]
    act = {x: [val(mul(x, root[i]), n) for i in range(n + 1)] for x in base}
    def hat(x, t):
        i, r = divmod(t, M)
        return min(TOP, act[x][i] * M + r)
    def norm(x, t):
        return (0, t) if x == 0 else (mul(root[-(-t // M)], x), t)
    def start(X):
        return X[1] if X[0] == 0 else val(X[0], n) * M
    def prod(X, Y):
        s = hat(X[0], start(Y))
        if s >= X[1]: return (0, TOP)
        return norm(mul(X[0], Y[0]), min(X[1], hat(X[0], Y[1])))
    K = sorted({norm(x, t) for x in base for t in S if x == 0 or val(x, n) * M < t})
    Kset = set(K)
    assert all(prod(X, Y) in Kset for X in K for Y in K)
    check_laws(K, prod, (0, TOP), start)
    def A(X, t):
        return start(prod(X, (0, t)))
    for a in range(len(marks)):
        for b in range(a + 1, len(marks)):
            for c in range(b + 1, len(marks)):
                p, q, r = marks[a], marks[b], marks[c]
                good = [x for x in base if x and val(x, n) == p and act[x][p] == q and act[x][q] == r]
                assert good
                X = (good[0], TOP)
                assert (start(X), A(X, p * M), A(X, q * M)) == (p * M, q * M, r * M)
                for s in range(lengths[q]):
                    assert A(X, q * M + s) == r * M + s
    print("blocks: base labels %d, lengths %s, new labels %d, levels %d: all laws and delayed stops hold"
          % (len(base), lengths, len(K), len(S) - 1))

def trimmed():
    n = 17; mul = laver_mul(n); N = 1 << n
    R = lambda j: N - (1 << j)
    x = 65551
    act = lambda u, j: n if j == n else val(mul(u, R(j)), n)
    print("row 65551 on levels 0,4,7,8:", [act(x, j) for j in (0, 4, 7, 8)])
    X = mul(R(act(x, 7)), x)
    H = closure(mul, [0, X] + [R(j) for j in (0, 4, 7, 8, 16)])
    levels = sorted({val(h, n) for h in H if h})
    check_laws(H, mul, 0, lambda h: val(h, n))
    rows = [v for v in H if v and val(v, n) == 0 and act(v, 0) == 4 and act(v, 4) == 8]
    below = [i for i in levels if i < 8]
    assert rows and below[-1] == 7
    for v in rows:
        assert act(v, 7) == n and all(act(X, i) < 16 for i in below[:-1])
    # no row at all in H passes the test of F
    count = 0
    for v in H:
        if not v: continue
        a = val(v, n); b = act(v, a); c = act(v, b)
        if c < n:
            count += 1
            assert any(act(v, i) == n for i in levels if i < c)
    print("trimmed: %d labels, levels %s, rows 0->4->8: %d, genuine triples: %d, none full"
          % (len(H), levels, len(rows), count))

def readings():
    n = 7; mul = laver_mul(n); N = 1 << n
    R = [(N - (1 << i)) % N for i in range(n)]
    act = {x: [val(mul(x, r), n) for r in R] + [n] for x in range(1, N)}
    found = []
    for g in range(1, N):
        a = val(g, n); b = act[g][a]; c = act[g][b]
        if c >= n: continue
        for h in range(1, N):
            u = val(h, n)
            if u < a and act[h][u] == a and b < act[h][a] < n:
                k = mul(g, h)
                if act[k][a] == c - 1:
                    found.append((g, h, (a, b, c), (u, a, act[h][a]), act[g][c - 1]))
    print("readings (g*h)(a)=c-1:", len(found), "pairs; with g(c-1) ordinary:",
          sum(f[4] < n for f in found), "; first:", found[:1])

def spread(sizes):
    """All pairs of triple rows g, h with marks at distance >= 2, and readings (g*h)(p)=c-1."""
    for n in sizes:
        mul = laver_mul(n); N = 1 << n
        R = [(N - (1 << i)) % N for i in range(n)]
        act = {x: [val(mul(x, r), n) for r in R] + [n] for x in range(1, N)}
        triples = []
        for x in act:
            a = val(x, n); b = act[x][a]; c = act[x][b]
            if c < n: triples.append((x, [a, b, c]))
        found = {}
        for g, G in triples:
            for h, H in triples:
                S = sorted(set(G + H))
                if min(q - p for p, q in zip(S, S[1:])) < 2: continue
                k = mul(g, h)
                if k == 0: continue
                for p in S:
                    for c in S:
                        if p < c and act[k][p] == c - 1:
                            # Proposition 8
                            assert len(S) >= 5 or (H[1] == p == G[0] and H[2] == G[2] == c)
                            found.setdefault(tuple(map(S.index, G + H + [p, c])), []).append((g, h, G, H, p, c))
        print("spread marks, size 2^%d, %d triple rows:" % (n, len(triples)),
              [(len(v), v[0]) for v in found.values()] or "no reading")

if __name__ == "__main__":
    t0 = time.time()
    blocks(3, set(), [1, 2, 4], [0, 1, 2])
    blocks(5, {1}, [1, 2, 2, 3, 3], [0, 1, 2, 4])
    trimmed()
    readings()
    spread(range(7, 13))
    print("seconds: %.1f" % (time.time() - t0))
