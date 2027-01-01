# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check_strong_tournaments.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the strong cardinal note. Requires Python 3.10+ only.

For d>=3 check the prefix and the templates for every possible new edge.
For d<=2 also build and check the full exponential suffix.
Enumerate the local square-test lemma in small finite algebras.
"""
from itertools import product


def diagram(L, x, d):
    # Keep the order type of the complete binary tree of paths, including ties.
    nodes = [x]
    for i in range((1 << d) - 1):
        nodes.extend(L[nodes[i]])
    return order([0] + nodes)


def order(seq):
    rank = {x: i for i, x in enumerate(sorted(set(seq)))}
    return tuple(rank[x] for x in seq)


def check_list(L):
    assert L[0] == (0, 0)
    seen = set()
    for t, (a, b) in enumerate(L[1:], 1):
        if (a, b) == (0, 0):
            continue
        assert 0 < min(a, b) < max(a, b) < t
        key = (min(a, b), max(a, b))
        assert key not in seen
        seen.add(key)


def build(d):
    assert d >= 1
    if d == 1:
        return [(0, 0)] * 3 + [(1, 2), (3, 1)]
    L = [(0, 0)] * 2  # zero, positive blank
    def blanks():
        L.append((0,0))
        return len(L)-1
    def edge(i,b,bit):
        assert i < b
        L.append((i,b) if bit == '0' else (b,i))
        return len(L)-1
    layer = {'':1}
    for _ in range(d-2):
        bs = [blanks(), blanks()]
        layer = {bit+s:edge(i,bs[int(bit)],bit)
                 for s,i in layer.items() for bit in '01'}
    a, b = {}, {}
    first = blanks()
    for s,i in layer.items():
        bit = s[-1:] or '0'
        a[s] = (bit+s, edge(i,first,bit))
    second = blanks()
    for s,i in layer.items():
        bit = '1' if a[s][0][0] == '0' else '0'
        b[s] = (bit+s, edge(i,second,bit))
    by_prefix = {word[:-1]:i for word,i in a.values()}
    dup = {s:edge(by_prefix[s],second,word[0]) for s,(word,_) in b.items()}
    third = blanks()
    for s in layer:
        # The earlier extra edge over a[s] used the bit for its prefix.
        earlier = b[a[s][0][:-1]][0][0]
        edge(a[s][1],third,'1' if earlier == '0' else '0')
        edge(b[s][1],third,'0')
        edge(dup[s],third,'1')
    return L


def check_depth(d):
    L = build(d)
    check_list(L)
    n = len(L) - 1
    assert n == (4 if d == 1 else 2**(d+1) + 2*d - 2)
    types = {diagram(L, i, d) for i in range(1, n+1)}
    w = n + 1
    trial = L + [(0, 0)]
    assert diagram(trial, w, d) in types
    for i in range(1, n+1):
        for edge in ((i, w), (w, i)):
            assert diagram(trial+[edge], w+1, d) in types
    if d <= 2:
        for mask in range(1 << n):
            w = len(L)
            L.append((0, 0))
            for i in range(1, n+1):
                L.append((i, w) if (mask >> (i-1)) & 1 else (w, i))
        check_list(L)
        assert all(diagram(L, t, d) in types for t in range(n+1, len(L)))
        seen = {}
        for a, b in L:
            if 0 < min(a, b) <= n < max(a, b):
                seen.setdefault(max(a, b), {})[min(a, b)] = int(a < b)
        assert len(seen) == 2**n
        assert all(len(D) == n and L[w] == (0, 0) for w, D in seen.items())
        assert len({tuple(D[i] for i in range(1,n+1)) for D in seen.values()}) == 2**n
    print(f'd={d}, n={n}, types={len(types)}, ' +
          (f'full N={len(L)-1}' if d <= 2 else 'all edge templates verified'))


def test_pair(f, g, x):
    return order((0, x, f[x], f[f[x]], g[x], g[g[x]]))


def check_lemma(n):
    # Extend [0,n] by one point. Enumerate ALL joint lifts satisfying the
    # rule, pruning a branch as soon as some pair has no possible copy.
    fs = list(product(*(range(i+1) for i in range(n+1))))
    m = n+1
    possible = {f: [f+(a,) for a in range(m+1)
                    if test_pair(f+(a,), f+(a,), m) in
                    {test_pair(f,f,i) for i in range(1,n+1)}] for f in fs}
    fs.sort(key=lambda f: len(possible[f]))
    pairs = {(f,g): {test_pair(f,g,i) for i in range(1,n+1)}
             for i,f in enumerate(fs) for g in fs[:i]}
    H = {}
    def visit():
        if len(H) == len(fs):
            for f in fs:
                for g in fs:
                    fg = tuple(f[u] for u in g)
                    assert H[fg][m] == H[f][H[g][m]]
            assert any(order([0, i]+[f[i] for f in fs]) ==
                       order([0, m]+[H[f][m] for f in fs]) for i in range(1,n+1))
            return 1
        f = fs[len(H)]
        total = 0
        for F in possible[f]:
            if all(test_pair(F,G,m) in pairs[f,g] for g,G in H.items()):
                H[f] = F
                total += visit()
                del H[f]
        return total
    count = visit()
    # A fresh point of height a must have old ancestors 0 through a-1.
    assert count == n
    print(f'n={n}, all {len(fs)} maps, {count} simultaneous lifts verified')


def root_type(L, x, mode):
    p, q = L[x]
    pp, qq = L[p][0], L[q][1]
    if mode == 'step':
        return (order([0, x, p, q]),)
    if mode == 'separate':
        return (order([0, x, p, pp]), order([0, x, q, qq]))
    if mode == 'joint':
        return (order([0, x, p, pp, q, qq]),)
    raise ValueError(mode)


def local_pass(L, mode):
    # Whether arbitrary new blanks and all edges from old x to a new
    # blank (in both orientations) have the required local copies.
    w = len(L)
    old = [set(col) for col in zip(*(root_type(L, x, mode) for x in range(1, w)))]
    trial = L + [(0,0)]
    for x in range(1, w):
        for edge in ((x,w), (w,x)):
            t = root_type(trial+[edge], w+1, mode)
            if any(v not in col for v, col in zip(t, old)):
                return False
    return True


def all_lists(n):
    L = [(0,0)]
    used = set()
    def recur(t):
        if t > n:
            yield L[:]
            return
        L.append((0,0))
        yield from recur(t+1)
        L.pop()
        for a in range(1,t):
            for b in range(a+1,t):
                if (a,b) in used:
                    continue
                used.add((a,b))
                for edge in ((a,b), (b,a)):
                    L.append(edge)
                    yield from recur(t+1)
                    L.pop()
                used.remove((a,b))
    yield from recur(1)


def local_minima():
    B = (0,0)
    for mode, L in [('step', build(1)),
                    ('separate', [B,B,B,(1,2),(3,1),(2,3)]),
                    ('joint', [B,B,B,(1,2),B,(4,1),B,(3,4),(6,3)])]:
        check_list(L)
        assert local_pass(L, mode)
        n = len(L)-1
        count = 0
        for k in range(1,n):
            for smaller in all_lists(k):
                count += 1
                assert not local_pass(smaller, mode)
        print(f'{mode}: minimum {n}, rejected {count} smaller lists')


def test_switch(L, n):
    """Use only parity switches to generate a row first nonzero after n."""
    p,q = zip(*L)
    zero = (0,) * len(L)
    def parity(g):
        bits = [0]
        for i in range(1,len(g)):
            assert 0 <= g[i] < i
            bits.append(1-bits[g[i]])
        return bits
    def switch(g,f,b):
        color = parity(g)
        return tuple(a if j == b else c for a,c,j in zip(g,f,color))
    def restrict(m,f):
        assert all(m[a]==0 for a in m)
        return switch(m,f,1)
    po,qo = parity(p),parity(q)
    live = [bool(p[x] and not qo[x]) for x in range(len(L))]
    C = [restrict(switch(q,zero,0),switch(p,zero,b)) for b in (0,1)]
    M = C
    run = [0]
    for i in range(1,len(L)):
        run.append(1+run[p[i]] if live[i] else 0)
    h = max(run[:n+1])
    for r in range(h+1):
        for b in (0,1):
            assert all(M[b][i] == (p[i] if run[i]>r and po[i]==b else 0)
                       for i in range(len(L)))
        if r == h:
            break
        new = []
        for b in (0,1):
            k = switch(C[b],restrict(M[1-b],q),0)
            new.append(restrict(C[b],switch(k,zero,1)))
        M = new
    assert any(any(row[n+1:]) and not any(row[:n+1]) for row in M)
    return h


def switch_suite():
    for d in range(1,9):
        L = build(d)
        n = len(L)-1
        w = len(L)
        # The all-wins-for-old-players pattern alone suffices.
        L += [(0,0)] + [(i,w) for i in range(1,n+1)]
        print(f'd={d}, parity switch separates after {test_switch(L,n)} recursions')


if __name__ == '__main__':
    switch_suite()
    local_minima()
    for depth in range(1, 9):
        check_depth(depth)
    for size in range(1, 5):
        check_lemma(size)
