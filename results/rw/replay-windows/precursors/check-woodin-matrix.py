# Provenance. Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/check-woodin-matrix.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite tests for the ordered graph and Boolean matrix principle.
Run with Python 3.10 or later, assertions enabled. No third-party packages.
Matrices are tuples of row bitsets. A proposed product can differ from the
full Boolean product away from the part inspected so far.
"""
from functools import cache
from itertools import product


def lowbit(r):
    assert r
    return (r & -r).bit_length() - 1


def mat(n, predicate):
    return tuple(sum(1 << y for y in range(n) if predicate(x, y)) for x in range(n))


def bit(A, x, y):
    return (A[x] >> y) & 1


@cache
def transpose(A):
    return mat(len(A), lambda x, y: bit(A, y, x))


def cap(A, B):
    return tuple(a & b for a, b in zip(A, B))


def neg(A):
    return tuple((1 << len(A)) - 1 - a for a in A)


@cache
def boolean(A, B):
    return tuple(sum(1 << y for y, col in enumerate(transpose(B)) if row & col)
                 for row in A)


def diag(n, x):
    return tuple((1 << x) if x == i else 0 for i in range(n))


def order(n):
    return mat(n, lambda i, j: i < j)


def graph(n, edges):
    assert all(0 <= x < y < n for x, y in edges)
    return mat(n, lambda x, y: (x, y) in edges or (y, x) in edges)


def verify(depth, G, starts, arrows, image, mult=boolean, show=False):
    """The callbacks are deterministic tables. All optional prefix choices
    use the first matching vertex, which suffices for the examples here."""
    n = len(G)
    O = order(n)
    assert G == transpose(G) and all(not bit(G, i, i) for i in range(n))
    assert n >= 1 and depth >= 1
    X, F = {0}, {O, G}
    sizes = [(len(X), len(F))]
    for _ in range(depth):
        Y, L = X.copy(), F.copy()
        # The input sets X,F stay frozen throughout the round.
        for x in X:
            L.add(diag(n, x))
        for A in F:
            L.update((neg(A), transpose(A)))
            if any(A):
                r = next(i for i, row in enumerate(A) if row)
                Y.update((r,lowbit(A[r])))
            for x in X:
                if A[x]:
                    Y.add(lowbit(A[x]))
                for t in X:
                    v = next((z for z in range(t+1, n)
                              if (G[z] ^ A[x]) & ((2 << t)-1) == 0), None)
                    assert v is not None, ("prefix", x, t, A)
                    Y.add(v)
            for B in F:
                L.add(cap(A, B))
                C = mult(A, B)
                L.add(C)
                for x, y in product(X, repeat=2):
                    choices = A[x] & transpose(B)[y]
                    assert bit(C, x, y) == bool(choices), "product"
                    if choices:
                        Y.add(lowbit(choices))
        for R in F:
            k = starts(R)
            assert 0 < k < n
            Y.add(k)
            for t in X:
                E = arrows(R, t)
                L.add(E)
                def h(A):
                    return image(R, t, A)
                active = sorted(X | {k})
                e = {}
                for x in active:
                    assert E[x].bit_count() == 1, "function"
                    e[x] = lowbit(E[x])
                    assert x >= k or x == e[x], "fixed"
                    Y.add(e[x])
                assert all(e[x] < e[y] for x, y in zip(active, active[1:])), "increasing"
                assert e[k] > max(k, t), "jump"
                for A in F:
                    L.add(h(A))
                assert h(O) == O, "order"
                assert all(not ((h(R)[x] ^ R[x]) & ((2 << t)-1))
                           for x in range(t+1)), "agreement"
                # Check every diagram both of whose paths were evaluated.
                for x in active:
                    if x in X and diag(n,x) in F and e[x] in X:
                        assert h(diag(n,x)) == diag(n,e[x]), "point"
                for A in F:
                    if h(A) not in F:
                        continue
                    for unary in (transpose, neg):
                        if unary(A) in F:
                            assert h(unary(A)) == unary(h(A)), "unary"
                    for B in F:
                        if h(B) not in F:
                            continue
                        for op in (cap, mult):
                            if op(A,B) in F:
                                assert h(op(A,B)) == op(h(A),h(B)), "binary"
        assert all(len(A) == n and all(0 <= r < (1 << n) for r in A) for A in L)
        X, F = Y, L
        sizes.append((len(X), len(F)))
    if show:
        print(f"depth {depth}, {n} vertices, (points,matrices) {sizes}")
    return sizes


def examples():
    identity = lambda R, t, A: A
    starts = lambda R: 1
    def shifts(n):
        def arrows(R, t):
            return mat(n, lambda x,y: (x == y == 0) or (0 < x <= 2 and y == x+1+t))
        return arrows
    verify(1, graph(3,set()), starts, shifts(3), identity, show=True)
    edges = {(0,2)}
    for z, pattern in enumerate(('000','001','011','100','110','111'), start=3):
        edges.update((i,z) for i,b in enumerate(pattern) if b == '1')
    G = graph(9,edges)
    verify(2, G, starts, shifts(9), identity, show=True)

    # Deleting the sole 111 prefix on {0,1,2} is fatal for this response.
    def expect_failure(label, *args):
        try:
            verify(*args)
        except AssertionError as err:
            reason = err.args[0]
            assert (reason[0] if isinstance(reason,tuple) else reason) == label
            print("rejected:", label)
        else:
            raise AssertionError("accepted broken board")
    expect_failure("prefix", 2, graph(9,edges-{(2,8)}), starts, shifts(9), identity)
    expect_failure("jump", 2, G, starts, lambda R,t: shifts(9)(R,0), identity)
    O = order(9)
    def broken(A,B):
        C = boolean(A,B)
        return ((C[0]^1,)+C[1:]) if A == B == O else C
    expect_failure("product", 2, G, starts, shifts(9), identity, broken)

    # The first three hits of a graph row encode an ordered pair.
    for m in range(1,9):
        seen = set()
        for x,y in product(range(m),repeat=2):
            a,b = sorted((x,y)) if x != y else (x,x+1)
            c = b + (1 if x < y else 2 if x > y else 3)
            row = (1 << a) | (1 << b) | (1 << c)
            p = lowbit(row)
            q = lowbit(row ^ (1 << p))
            r = lowbit(row ^ (1 << p) ^ (1 << q))
            decoded = (p,q) if r==q+1 else (q,p) if r==q+2 else (p,p)
            assert decoded == (x,y)
            seen.add(decoded)
        assert len(seen) == m*m
    print("ordered pair tests:", sum(m*m for m in range(1,9)))




def check_separation():
    # A sole discrepancy outside the inspected square can disappear if we
    # inspect just row 0 of a product. The global first occupied cell finds it.
    n = 4
    C = mat(n, lambda x,y: (x,y) == (2,3))
    U = mat(n, lambda x,y: True)
    blank = (0,) * n
    assert boolean(U,C) != blank
    assert bit(boolean(U,C),0,0) == bit(blank,0,0)
    r = next(i for i,row in enumerate(C) if row)
    assert (r,lowbit(C[r])) == (2,3)
    print("hidden discrepancy exposed:", (r,lowbit(C[r])))


def check_sequence_code():
    # Test the endpoint convention from section 7. Indices can double as
    # vertices. Every fully encoded row here has both interval markers.
    # Later rows only need to mark vertex membership and incident edges.
    count = 0
    for mask in range(1 << 8):
        sizes = [2,0,3,1]
        intervals = []
        stop = 0
        for i, size in enumerate(sizes):
            start = max(stop,i) + 1
            stop = start+1+size
            intervals.append((start,stop))
        R = [0]*(stop+1)
        original = []
        pos = 0
        for i,(b,c) in enumerate(intervals):
            R[i] |= (1 << b) | (1 << c)
            edges = set()
            for x in range(b+1,c):
                R[x] |= 1 << x
                for y in range(b+1,c):
                    if x == y:
                        continue
                    if mask & (1 << pos):
                        R[x] |= 1 << y
                        edges.add((x,y))
                    pos += 1
            original.append(edges)
        assert pos == 8
        for i,(b,c) in enumerate(intervals):
            bounds = [y for y in range(len(R)) if bit(R,i,y) and not bit(R,y,y)]
            assert bounds == [b,c]
            assert {(x,y) for x,y in product(range(b+1,c),repeat=2)
                    if x!=y and bit(R,x,y)} == original[i]
        count += 1
    print("four-graph interval encodings:", count)


if __name__ == '__main__':
    assert __debug__
    examples()
    check_separation()
    check_sequence_code()
