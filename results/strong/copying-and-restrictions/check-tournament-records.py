# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-tournament-records.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Deterministic checks for tournament-records.md. Python 3.10+. No packages."""
from itertools import combinations
from math import isqrt


def circulant(n, steps):
    steps = set(steps)
    assert all(((i in steps) + ((n-i) in steps)) == 1 for i in range(1,n))
    assert all(0 < i < n for i in steps)
    return [sum(1 << ((i+d) % n) for d in steps) for i in range(n)]


def prime(p):
    return p >= 2 and all(p%i for i in range(2,isqrt(p)+1))


def paley(p):
    assert prime(p) and p%4 == 3
    return circulant(p, {i*i % p for i in range(1,p)})


def bit(x):
    return 1 << x


def vertices(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length()-1
        mask ^= t


def cycle_opponent(W,x,y):
    """x beats y. Seek the first z>y with y beating z and z beating x."""
    assert W[x] & bit(y)
    Z = (W[y] & ~(W[x] | bit(x))) >> (y+1)
    if Z:
        return y + (Z & -Z).bit_length()
    return None


def closure(W, seed, wins=None):
    """wins is an integer bitset of desired wins, or None for all follow-ups."""
    C = list(seed)
    for i,x in enumerate(C):
        for y in C[:i]:
            a,b = (x,y) if W[x] & bit(y) else (y,x)
            if wins is not None and (not wins & bit(a) or wins & bit(b)):
                continue
            z = cycle_opponent(W,a,b)
            if z is not None and z not in C:
                C.append(z)
    return C


def answers(W, C, wins):
    out = bit(len(W))-1
    for i in C:
        out &= ~(W[i] | bit(i)) if wins & bit(i) else W[i]
    return list(vertices(out))


def test_seed(W, seed):
    """Split on the requested bit whenever an opponent enters.
    A leaf represents all arbitrary completions on unqueried players.
    Return (number of leaves visited, max size visited, first failure or None).
    """
    leaves = depth = 0
    def visit(C, win, loss, possible):
        nonlocal leaves,depth
        for x in C:
            if not win & bit(x):
                continue
            for y in vertices(loss & W[x]):
                z = cycle_opponent(W,x,y)
                if z is None or (win | loss) & bit(z):
                    continue
                one = visit(C+[z],win|bit(z),loss,possible & ~(W[z] | bit(z)))
                if one is not None:
                    return one
                return visit(C+[z],win,loss|bit(z),possible & W[z])
        leaves += 1
        depth = max(depth,len(C))
        if not possible:
            assert set(closure(W, seed, win)) == set(C)
            assert not answers(W,C,win)
            return (seed,list(vertices(win)),C)
        return None

    S = sum(bit(x) for x in seed)
    for pattern in range(bit(len(seed))):
        win = sum(bit(x) for i,x in enumerate(seed) if pattern & bit(i))
        pool = bit(len(W))-1
        for x in seed:
            pool &= ~(W[x] | bit(x)) if win & bit(x) else W[x]
        fail = visit(list(seed),win,S ^ win,pool)
        if fail is not None:
            return leaves,depth,fail
    return leaves,depth,None


def check_all(W,k):
    count = depth = 0
    for seed in combinations(range(len(W)),k):
        leaves,d,fail = test_seed(W,seed)
        count += leaves
        depth = max(depth,d)
        if fail is not None:
            return count,depth,fail
    return count,depth,None


def all_circulants():
    count = 0
    for n in range(3,22,2):
        for mask in range(bit(n//2-1)):
            steps = {1} | {i if (mask >> (i-2)) & 1 else n-i
                           for i in range(2,n//2+1)}
            W = circulant(n,steps)
            assert len(closure(W,[0,1])) == n
            count += 1
    return count


# Lower bound for the adaptive game with two starting vertices.
# We enumerate tournaments up to independent permutations of the in- and
# out-neighborhoods of the first vertex, then allow every order on the rest.
from functools import lru_cache, reduce
from itertools import permutations, product
from operator import or_, and_


@lru_cache(None)
def types(n):
    """All unlabeled tournaments of order n, by adding one vertex."""
    if n == 1:
        return [(0,)]
    found = set()
    for T in types(n-1):
        for last in range(bit(n-1)):
            W = tuple(mask | (0 if last & bit(i) else bit(n-1))
                      for i,mask in enumerate(T)) + (last,)
            # The lexicographically least encoding among degree-sorted
            # orders gives an isomorphism invariant, retaining all ties.
            groups = [[i for i in range(n) if W[i].bit_count() == d]
                      for d in range(n)]
            variants = []
            for perm in product(*(permutations(G) for G in groups)):
                order = sum(perm, ())
                variants.append(tuple(sum(bit(j) for j,v in enumerate(order)
                                          if W[u] & bit(v)) for u in order))
            found.add(min(variants))
    return sorted(found)


def first_vertex_orders(W, constraints, prefix=1, pending=None):
    """Start with player 0. An open requirement tests the first later member
    of S, if one appears. It must be in G. Earlier members are irrelevant.
    """
    if pending is None:
        pending = constraints[0]
    future = (bit(len(W))-1) ^ prefix
    if not future:
        return True
    for v in vertices(future):
        m = bit(v)
        if any(S & m and not G & m for S,G in pending):
            continue
        rest = future ^ m
        new = [(S,G) for S,G in pending if not S & m]
        new.extend(constraints[v])
        # Any still necessary first hit must have some good option left.
        if any(S & rest and not G & rest for S,G in new):
            continue
        if first_vertex_orders(W,constraints,prefix|m,new):
            return True
    return False


def admits_order(W):
    full = bit(len(W))-1
    req = [[] for _ in W]
    for x in range(len(W)):
        for y in vertices(W[x]):
            S = W[y] & ~(W[x] | bit(x))
            # Four prescribed outcomes on x,y must each be possible.
            if not (S and W[x]&W[y] and W[x]&~(W[y]|bit(y))
                    and full & ~(W[x]|W[y]|bit(x)|bit(y))):
                return False
            # A third vertex z from S is good iff within S it wins and loses.
            G = sum(bit(z) for z in vertices(S)
                    if W[z] & S and S & ~(W[z] | bit(z)))
            if not G and y==0:
                return False
            req[y].append((S,G))
    return first_vertex_orders(W,req)


def lower_bound():
    counts = {}
    assert [len(types(n)) for n in range(1,7)] == [1,1,2,4,12,56]
    for n in range(7,11):
        for a in range(3,n-4):
            b = n-1-a
            if (a-1)*b < 3*a:
                continue
            def neighborhoods(h):
                return [T for T in types(h) if all(0 < w.bit_count() < h-1 for w in T)]
            # 0 loses to A, wins over B. R marks wins of A over B.
            rows = [z for z in range(bit(b)) if 1 <= z.bit_count() <= b-3]
            count = 0
            for R in product(rows,repeat=a):
                if reduce(or_,R) != bit(b)-1 or reduce(and_,R):
                    continue
                A = [(v << (a+1)) | bit(0) for v in R]
                B = [sum(bit(i+1) for i,z in enumerate(R) if not z & bit(j))
                     for j in range(b)]
                for U,V in product(neighborhoods(a), neighborhoods(b)):
                    W = [((bit(b)-1) << (a+1))]
                    W.extend((u << 1) | z for u,z in zip(U,A))
                    W.extend((v << (a+1)) | z for v,z in zip(V,B))
                    count += 1
                    assert not admits_order(W), W
            counts[n,a,b] = count
    print("Rejected configurations (n, in, out):",counts)
    assert sum(counts.values()) == 376044
    assert admits_order(paley(11))


def try_orders():
    from random import Random
    rng = Random(314159)
    for p in (67,127,311):
        W = paley(p)
        furthest = trials = 0
        for _ in range(100):
            order = list(range(p))
            rng.shuffle(order)
            R = [sum(bit(j) for j,v in enumerate(order) if W[u]&bit(v))
                 for u in order]
            for i,S in enumerate(combinations(range(p),3)):
                if test_seed(R,S)[2] is not None:
                    trials += 1
                    furthest = max(furthest,i)
                    break
            else:
                print("Success",p,order)
                break
        print(p,"orders rejected",trials,"most lexicographic triples passed before failure",furthest)


def main():
    try_orders()
    lower_bound()
    W = paley(11)
    print("Adaptive pairs, Paley(11):",check_all(W,2))
    assert check_all(W,2) == (266,3,None)
    # Independent enumeration, every full record and every unordered pair.
    count = 0
    for S in combinations(range(11),2):
        for A in range(1<<11):
            C = closure(W,S,A)
            assert answers(W,C,A)
            count += 1
    print("Full pair checks on 11 players:",count)
    assert count == 112640
    print("Unconditional closure of (0,1):",closure(W,[0,1]))
    print("On (0,1,2) want to beat just 1:",answers(W,[0,1,2],bit(1)))
    C = closure(W,[0,1,2],bit(1))
    assert C == [0,1,2,3] and not answers(W,C,bit(1))
    print("After adding 3:",answers(W,C,bit(1)))
    print("Circulants with step 1, sizes 3 to 21:",all_circulants())
    P = [p for p in range(11,312,4) if prime(p)]
    for p in P:
        W = paley(p)
        assert check_all(W,2)[2] is None
        assert len(closure(W,[0,1])) == p
        assert any(test_seed(W,S)[2] is not None for S in [(0,1,2),(0,1,3)])
    print("Pairs pass, a triple fails:",len(P),"primes",P)


if __name__ == "__main__":
    main()
