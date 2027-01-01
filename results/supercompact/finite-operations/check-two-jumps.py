# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-two-jumps.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite controls for two-jumps.md, not a search for full witnesses.

No external packages. The first check is a complete all-input model of
the copying and replay rules after removing the seven constructors.
The later checks exercise the operators used in the lower argument.
"""
from itertools import product


def check_sparse():
    A = [{} for _ in range(3)]
    B = [{} for _ in range(6)]
    C = [{} for _ in range(18)]
    k, p, L, r, s = 2, 4, 5, 12, 17
    B[p] = {0: 0, 1: 1, 2: 3}
    B[L] = {0: 0, 1: 0}
    C[s] = {0: 0, 1: 1, 2: 13, 3: 14, 4: 15, 5: 16}
    C[r] = {i: i + 6 for i in range(len(B))}
    for i, row in enumerate(B):
        C[C[r][i]] = dict(row)
    C[C[s][p]] = {0: 0, 1: 1, 2: 2, 13: 14}
    C[C[s][L]] = {0: 0, 1: 0, 2: r}

    for table in (A, B, C):
        for f, row in enumerate(table):
            assert all(0 <= x < f and 0 <= y < f for x,y in row.items())

    def check_copy(source, target, h):
        assert set(h) == set(range(len(source)))
        assert all(h[x] < h[x+1] for x in range(len(source)-1))
        assert all(h[x] == x for x in range(k)) and h[k] > k
        for f,x in product(range(len(source)),repeat=2):
            row = target[h[f]]
            assert (x in source[f]) == (h[x] in row)
            if x in source[f]:
                assert row[h[x]] == h[source[f][x]]

    check_copy(A, B, B[p])
    check_copy(B, C, C[s])
    assert set(B[L]) == set(range(k)) and max(B[L].values()) < k
    assert k not in C[s].values()
    assert C[C[s][L]][k] == r
    for f,x in product(range(len(B)),repeat=2):
        assert C[r][f] < C[s][k]
        assert C[C[r][f]].get(x) == B[f].get(x)
    assert C[C[r][p]][k] == 3
    assert C[C[s][p]][k] == 2
    print('Sparse control: all inputs pass. 18 labels, two gap values 3 and 2.')


def inverse(f):
    rev = {}
    for x in sorted(f):
        rev.setdefault(f[x], x)
    return rev


def diff(f,g):
    return {x:y for x,y in f.items() if x not in g}


def domain(f,t):
    identity = {x:x for x in range(t)}
    return diff(identity,diff(identity,f))


def check_operations():
    count = 0
    for entries in product([None,0,1,2,3],repeat=4):
        f = {x:y for x,y in enumerate(entries) if y is not None}
        rev = inverse(f)
        assert all(rev[y] <= x for x,y in f.items())
        assert all(f[x] == y for y,x in rev.items())
        assert set(domain(rev,4)) == set(f.values())
        assert set(domain(f,4)) == set(f)
        if f:
            assert inverse({x:0 for x in f})[0] == min(f)
        count += 1
    print('First inverse, domain, range and minimization:',count,'partial maps.')

    # Simulate the two-column step of the calculation lemma. Input n is
    # the size of the coordinate box. Table rows are genuine partial maps.
    n = 4
    table = [{} for _ in range(n)]
    def add(row):
        assert all(max(x,y) < len(table) for x,y in row.items())
        table.append(row)
        return len(table)-1
    pairs = sorted(product(range(n),repeat=2),key=lambda p:(max(p),*p))
    label = {(x,y):add({x:y}) for x,y in pairs}
    t = len(table)
    first = {u:x for (x,y),u in label.items()}
    ident = {x:x for x in range(t)}
    def parallel(f,g):
        return {x:table[f[x]][g[x]] for x in f.keys() & g.keys()
                if g[x] in table[f[x]]}
    second = parallel(ident,first)
    prefixes = {i:add({x:x for x in range(i)}) for i in range(n)}
    prefix_name = add(prefixes)
    prefix_column = parallel({x:prefix_name for x in range(t)},second)
    less = parallel(prefix_column,first)
    assert set(less) == {u for (x,y),u in label.items() if x<y}
    for mask in range(1 << (n*n)):
        accepted = {u:u for j,u in enumerate(label.values()) if (mask>>j)&1}
        restricted = diff(second,diff(ident,accepted))
        exists = domain(inverse(restricted),n)
        assert set(exists) == {y for (x,y),u in label.items() if u in accepted}
    print('Columns, comparison, existential projection: all 65536 binary relations.')


if __name__ == '__main__':
    check_sparse()
    check_operations()
