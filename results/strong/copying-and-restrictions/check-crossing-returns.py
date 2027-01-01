# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-crossing-returns.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the crossing-returns note. Python 3.10+, standard library.
These are diagrams of the positional rules, NOT full search-preserving boards.
Run with assertions enabled.
"""
from itertools import combinations


def orders(m):
    """All transitive subrelations of the usual strict order on 1,...,m.
    Also add the isolated point 0. Store reflexive upper sets as bit masks.
    """
    uppers = [1 << i for i in range(m+1)]
    def generate(i):
        if i == 0:
            yield tuple(uppers)
            return
        for mask in range(1 << (m-i)):
            tail = mask << (i+1)
            if all(not (tail >> j & 1) or not (uppers[j] & ~tail)
                   for j in range(i+1, m+1)):
                uppers[i] = (1 << i) | tail
                yield from generate(i-1)
    yield from generate(m)


def pos(a):
    return a, -1, 0, 0


def group(a, i, bit, n):
    return [(a, i, bit, t) for t in range(n+1)]


def marked_between(bits, x, z):
    """A search with r=2, t=1 ignoring earlier replies, with singleton witnesses."""
    return min((v for v in bits if x < v < z and bits[v]), default=z)


def verify_map(A, B, f):
    values = [f[x] for x in sorted(f)]
    assert all(v < w for v,w in zip(values, values[1:]))
    assert all(A[x] == B[f[x]] for x in f)


def diagram(n, up):
    I = range(len(up))
    X = {}
    for a in range(n+1):
        X[pos(a)] = 0
        for j in I:
            for bit in (0,1):
                if (a < n and j == 0 and bit == 0):
                    continue
                X.update((v,bit) for v in group(a,j,bit,n))
    D = [group(n,i,0,n) for i in I]
    R = [group(n,i,1,n) for i in I]
    Y, G, inv = [], [], []
    for i in I:
        # Delete exactly the primary (zero) strings above i in the poset.
        omit = {x for j in I if up[i] >> j & 1 for x in D[j]}
        domain = [x for x in X if x not in omit]
        relabel = dict(zip(R[i], D[i]))
        tail = [x for x in domain if x > R[i][-1]]
        relabel.update((x,(n,i,0,n+1+t)) for t,x in enumerate(tail))
        g = {relabel.get(x,x):x for x in domain}
        y = {v:X[x] for v,x in g.items()}
        assert len(g) == len(domain)
        d = D[i][0]
        assert {x:X[x] for x in X if x < d} == {x:y[x] for x in y if x < d}
        assert X[d] == 0 and y[d] == 1 and g[d] > max(y)
        assert all(g[x] == x for x in y if x < d)
        assert [v for v in y if v >= d and y[v]][:n+1] == D[i]
        assert [g[v] for v in D[i]] == R[i]
        assert [v for v in X if v >= d and X[v]][:n+1] == R[i]
        if i+1 < len(up):
            assert R[i][-1] < D[i+1][0]
        verify_map(y,X,g)
        Y.append(y)
        G.append(g)
        inv.append({x:v for v,x in g.items()})

    for i,j in combinations(I,2):
        nested = bool(up[i] >> j & 1)
        assert (inv[i].keys() < inv[j].keys()) == nested
        assert D[i][0] in inv[j] and D[i][0] not in inv[i]
        if nested:
            k = {v:inv[j][x] for v,x in G[i].items()}
            verify_map(Y[i],Y[j],k)
            assert all(G[i][v] == G[j][k[v]] for v in k)
            assert not any(D[j][0] <= x < R[j][0] for x in inv[i])
        else:
            assert all(x in inv[i] for x in D[j]+R[j])
            x, z = inv[i][D[j][0]], inv[i][R[j][0]]
            assert G[j][G[i][x]] == G[i][z] == R[j][0]
            assert Y[i][x] == 0 and Y[j][G[i][x]] == 1
            assert z == min(v for v in Y[i] if v >= x and Y[i][v])
            assert marked_between(Y[i],x,z) == z
            assert marked_between(X,G[i][x],G[i][z]) == G[i][z]
            # One extra mark invalidates the test even without mixed faces.
            assert marked_between({**X,D[j][1]:1},D[j][0],R[j][0]) != R[j][0]

    shifts = []
    for i in range(n):
        s = {x:inv[0][(x[0]+(x[0]>=i),*x[1:])] for x in X if x < pos(n)}
        verify_map(X,Y[0],s)
        assert min(v for v in s if v != s[v]) == pos(i)
        assert all(s[pos(j)] == pos(j+(j>=i)) for j in range(n))
        shifts.append(s)
    for i in range(n):
        for j in range(i,n-1):
            for x in shifts[i]:
                assert shifts[i].get(shifts[j][x]) == shifts[j+1].get(shifts[i][x])

    def iterate(x):
        for _ in range(n):
            x = shifts[0][x]
        return x
    q = group(0,0,1,n)[0]
    assert pos(0) < q < pos(1) and iterate(q) == D[0][0]
    generated = {G[0][iterate(x)] for x in X if x < pos(1)}
    assert all(x in generated for j in I if j for x in D[j]+R[j])


def check_positions(n):
    # Slot deletion and adjacent slides, including the identity at i=n.
    images = [tuple(k+(k>=i) for k in range(n)) for i in range(n+1)]
    count = 0
    for size in range(1,n+1):
        for slots in combinations(range(n+1),size):
            assert any(set(slots) <= set(a) for a in images)
            for i in range(n):
                if i not in slots or i+1 in slots:
                    continue
                old = tuple(images[i+1].index(v) for v in slots)
                assert i in old
                assert tuple(images[i][v] for v in old) == tuple(v+(v==i) for v in slots)
                assert images[i][:min(old)] == images[i+1][:min(old)]
                count += 1
    # Abstract all possible strict shift paths by their current interval and
    # the number of new blocks already required. Fixed steps leave both unchanged.
    paths = {(k,0) for k in range(n+1)}
    for steps in range(n+1):
        for k,t in paths:
            assert steps == t <= k <= n
            assert n+t <= 2*n
            if k < n:
                assert n+t+1 <= 2*n
            if k < n-1:
                assert n+t+2 <= 2*n
        paths = {(j,t+1) for k,t in paths for j in range(k+1,n+1)}
    assert not paths
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = []
    for m in range(1,7):
        count = 0
        for up in orders(m):
            diagram(2,up)
            count += 1
        counts.append(count)
    assert counts == [1,2,7,40,357,4824]
    print("Orders on m=1,...,6 with fixed linear extension, plus isolated 0:",counts)
    print("Checked positional maps and two-entry crossing tests at n=2 for",sum(counts),"orders.")
    for n in range(3,13):
        for up in orders(3):
            diagram(n,up)
    print("Checked all seven m=3 cases also at n=3,...,12.")
    print("Verified",sum(check_positions(n) for n in range(2,13)),
          "slides and checked the strict-shift bound through n=12.")
    print("No claim of preservation for arbitrary recursive searches on these examples.")
