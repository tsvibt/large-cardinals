# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-lift-tables.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Exact finite tests for the algebras in supercompact-lift-tables.md.
Python 3.10+, no dependencies. No infinite embeddings are simulated.
"""
from itertools import permutations, product, combinations_with_replacement
from collections import deque, Counter
from functools import cache
from math import comb, lcm

def words(n, h):
    return sorted(tuple(reversed(v)) for k in range(h+1)
                  for v in combinations_with_replacement(range(n), k))

def add(u, v):
    """Add Cantor normal forms represented as lists of exponents."""
    return tuple(d for d in u if not v or d >= v[0]) + v

def gap(a, b, x):
    """Increase the tail by omega**b after the cut a."""
    if x < a:
        return x
    j = 0
    while j < len(a) and x[j] == a[j]:
        j += 1
    tail = x[j:]
    assert add(a, tail) == x
    return add(a, add((b,), tail))

def insert(a, b, x):
    if x[:len(a)] == a and (len(a) == len(x) or x[len(a)] <= b):
        return a + (b,) + x[len(a):]
    return x

@cache
def count(n, h):
    if not n or not h:
        return 1
    return (1+count(n-1, h))*count(n, h-1)

def check_table(n, h):
    w = words(n,h)
    idx = {x:i for i,x in enumerate(w)}
    generators = []
    probes = words(n,h+2)
    for t in w[1:]:
        a, b = t[:-1], t[-1]
        g = tuple(idx[insert(a,b,x)[:h]] for x in w)
        assert sorted(g) == list(g)
        for x in probes:
            assert gap(a,b,x) == insert(a,b,x)
            assert w[g[idx[x[:h]]]] == gap(a,b,x)[:h]
        generators.append(g)
    ident = tuple(range(len(w)))
    dist, queue, images = {ident:0}, deque([ident]), set()
    while queue:
        f = queue.popleft()
        im = frozenset(f)
        assert im not in images
        images.add(im)
        for g in generators:
            gf = tuple(g[i] for i in f)
            if gf not in dist:
                dist[gf] = dist[f] + 1
                queue.append(gf)
    assert len(w) == comb(n+h, h)
    assert len(dist) == count(n,h)
    assert max(dist.values()) == comb(n+h-1,n)
    print(f"{n=:2} {h=:2}  states={len(w):3}  maps={len(dist):6}  diameter={max(dist.values()):2}")
    if (n,h) == (2,2):
        print("words:",w)
        print("maps by minimum number of moves:",dict(sorted(Counter(dist.values()).items())))
        print("generators:",generators)

def cross(w, i):
    x, y = w[i:i+2]
    return w[:i] + (y, x & y) + w[i+2:]

def crossings(pi):
    """Take pi back to the original order by swapping adjacent inversions.
    Compute dependencies on bit masks instead of running all binary inputs.
    Bitwise OR here collects variables needed in a conjunction.
    """
    p, masks = list(pi), [1<<i for i in pi]
    while p != sorted(p):
        i = next(i for i in range(len(p)-1) if p[i]>p[i+1])
        p[i],p[i+1] = p[i+1],p[i]
        a,b = masks[i:i+2]
        masks[i:i+2] = [a | b, a]
    return masks

def check_permutation(pi):
    n = len(pi)
    pos = [pi.index(i) for i in range(n)]
    forced = [sum(1<<j for j in range(i,n) if pos[j]<=pos[i]) for i in range(n)]
    assert crossings(pi) == forced
    # Dynamic count of increasing subsequences ending at each position.
    ends = []
    for i, x in enumerate(pi):
        ends.append(1+sum(ends[j] for j in range(i) if pi[j]<x))
    expected = 1+sum(ends)
    if n <= 6:
        fixed = set()
        for mask in range(1<<n):
            out = sum(1<<i for i,f in enumerate(forced) if mask & f == f)
            fixed.add(out)
            assert all(not (out>>i&1) or out & f == f for i,f in enumerate(forced))
        assert len(fixed)==expected
    return expected

def check_braid():
    for v in product(range(2), repeat=3):
        assert cross(cross(cross(v,0),1),0)==cross(cross(cross(v,1),0),1)
    # All reduced paths to the same ordering must yield the same dependencies.
    for n in range(1,9):
        counts = []
        for p in permutations(range(n)):
            counts.append(check_permutation(p))
            if n <= 6:
                # Symbolically transfer a single adjacent descent.
                pos = {i:p.index(i) for i in range(n)}
                base = [sum(1<<j for j in range(i,n) if pos[j]<=pos[i]) for i in range(n)]
                for k in range(n-1):
                    hi, lo = p[k:k+2]
                    if hi <= lo:
                        continue
                    prev = p[:k]+(lo,hi)+p[k+2:]
                    prev_masks = crossings(prev)
                    got = [m | (1<<hi if m>>lo&1 else 0) for m in prev_masks]
                    assert got == base
        assert min(counts)==n+1 and max(counts)==1<<n
        print(f"{n} strands: checked {len(counts):,} permutations, range {min(counts)}..{max(counts)}")

def step(w,i):
    """Slots numbered from 0 here. Implement a crossing from the right."""
    out = list(w)
    saw_left = False
    for k in range(len(w)-1,-1,-1):
        if w[k]==i:
            saw_left = True
            out[k] = i+1
        elif w[k]==i+1 and not saw_left:
            out[k] = i
    return tuple(out)

def run(w, moves):
    for i in moves:
        w = step(w,i)
    return w

def probes(m):
    # All first symbols with an ordered list of distinct later symbols.
    return [(x,)+p for k in range(m+1)
            for p in permutations(range(m),k) for x in range(m)]

def normalize(w):
    return w[:1]+tuple(x for i,x in enumerate(w[1:],2) if x not in w[i:])

def period_stats(m, moves):
    """Trace labeled wires through one permutation order."""
    pi = tuple(run((x,), moves)[0] for x in range(m))
    q, p = 1, pi
    while p != tuple(range(m)):
        p = tuple(pi[j] for j in p)
        q += 1
    slots = list(range(m))
    crossed = Counter()
    transient = 0
    for t in range(1,q+1):
        for i in moves:
            a,b = slots[i:i+2]
            pair = tuple(sorted((a,b)))
            crossed[pair] += 1
            if crossed[pair] == 2:
                transient = t
            slots[i:i+2] = [b,a]
    assert slots == list(range(m)) and all(v%2 == 0 for v in crossed.values())
    return q, transient

def transient_bound(m):
    return max([m]+[lcm(a,b) for a in range(1,m) for b in range(1,m+1-a)])

def split_cycle(a,b):
    """A shortest positive swap sequence for the interlaced cycles in the proof."""
    m = a+b
    X,Y = list(range(a-1))+[a], [a-1]+list(range(a+1,m))
    desired = [0]*m
    for cycle in (X,Y):
        for i,x in enumerate(cycle):
            desired[cycle[(i+1)%len(cycle)]]=x
    slots, moves = list(range(m)), []
    for i,x in enumerate(desired):
        j = slots.index(x)
        while j>i:
            slots[j-1],slots[j] = slots[j],slots[j-1]
            moves.append(j-1)
            j-=1
    return tuple(moves), (X[0],Y[1%b])

def check_extremal():
    for m in range(2,16):
        t = tuple(range(m-1))
        assert period_stats(m,t)==(m,m)
        assert len(set(run((m-2,m-1),t*(m-1))))==2
        assert len(set(run((m-2,m-1),t*m)))==1
        for a in range(1,m):
            b = m-a
            moves,w = split_cycle(a,b)
            h = lcm(a,b)
            # Length one cycles together have no crossing, so skip that case.
            if h==1: continue
            assert period_stats(m,moves)==(h,h)
            assert len(set(run(w,moves*(h-1))))==2
            assert len(set(run(w,moves*h)))==1
    print("Maximum transients for m=2 through 15:",[transient_bound(m) for m in range(2,16)])

def check_monoid(m):
    ws = probes(m)
    idx = {w:i for i,w in enumerate(ws)}
    gens = [tuple(idx[normalize(step(w,i))] for w in ws) for i in range(m-1)]
    start = tuple(range(len(ws)))
    seen, queue = {start:()}, deque([start])
    while queue:
        f=queue.popleft()
        for i,g in enumerate(gens):
            h=tuple(g[j] for j in f)
            if h not in seen:
                seen[h]=seen[f]+(i,)
                queue.append(h)
    # Compare the wire prediction with powers of every transformation.
    maximum = 0
    for f,moves in seen.items():
        q,d = period_stats(m,moves)
        powers = [start]
        for _ in range(2*q):
            powers.append(tuple(f[j] for j in powers[-1]))
        assert powers[q] == powers[2*q]
        assert d == next(i for i in range(q+1) if powers[i] == powers[i+q])
        assert q == next(i for i in range(1,q+1) if powers[q] == powers[q+i])
        maximum = max(maximum,d)
    assert maximum == transient_bound(m)
    counts = []
    for k in range(1,m+2):
        columns = [i for i,w in enumerate(ws) if len(w)<=k]
        counts.append(len({bytes(ws[f[i]][0] for i in columns) for f in seen}))
    assert counts[-1]==len(seen)
    # For m through 4 even distinct-letter inputs suffice.
    unique = [i for i,w in enumerate(ws) if len(w)==len(set(w))]
    assert len({bytes(ws[f[i]][0] for i in unique) for f in seen}) == len(seen)
    assert counts=={2:[2,4,4],3:[6,47,66,66],4:[24,1421,5277,6256,6256]}[m]
    print(f"{m} slots: distinct actions by probe length {counts}")

def check_repeated():
    p,q = (), (0,0)
    for m in range(2,7):
        if m <= 4:
            check_monoid(m)
        half = tuple(i for j in range(1,m) for i in range(j-1,-1,-1))
        for w in probes(m):
            assert run(w,half)==tuple(m-1-min(w[i:]) for i in range(len(w)))
            assert run(w,half+half)==(w[-1],)*len(w)
            assert run(w,p)==run(w,q) or len(set(w))==m
            if m>=3:
                assert run(w,(0,1,0)) == run(w,(1,0,1))
        assert run(tuple(range(m)),p)!=run(tuple(range(m)),q)
        print(f"{m} slots: half twist, full twist and lower-bound pair checked")
        suffix = (m-1,)*2 + (m-2,)*3
        p,q = p+suffix,q+suffix


if __name__ == "__main__":
    check_extremal()
    check_repeated()
    check_braid()
    for n,h in [(1,5),(2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2),(5,2)]:
        check_table(n,h)
    print("All finite checks passed.")
