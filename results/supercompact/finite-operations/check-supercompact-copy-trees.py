# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-supercompact-copy-trees.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite tests for supercompact-copy-trees.md. Python 3.10+, no dependencies.

These test finite theorems. They do not simulate elementary embeddings.
An absent edge leaves the tree unchanged. A present edge enters that subtree.
"""
from collections import deque
from itertools import product, chain

def count(m, h):
    n = 1
    for _ in range(h):
        n = (1+n)**m
    return n

def budget(m, k):
    t = 0
    n = 1
    while n < m**k:
        t += 1
        n = (1+n)**m
    return t

def trees(m, h):
    # IDs are stable across heights. The empty tree is 0, absent edge -1.
    pool = [(-1,)*m]
    for _ in range(h):
        old = pool
        pool = list(product(range(-1,len(old)),repeat=m))
        # rebuild in order, as new products interleave with older ones
        threshold = max(max(w) for w in old)+1
        pool = old + [v for v in pool if max(v)>=threshold]
        assert len(set(pool)) == len(pool)
    assert len(pool)==count(m,h)
    return pool

def observe(pool, t):
    return tuple(i for i,u in enumerate(pool[t]) if u!=-1)

def signatures(pool, m):
    """Observable equivalence using continuations of increasing length."""
    classes = [0]*len(pool)
    sizes = [1]
    while len(set(classes)) < len(pool):
        seen, new = {}, []
        for t,v in enumerate(pool):
            key = (observe(pool,t), tuple(classes[x] if x!=-1 else classes[t] for x in v))
            new.append(seen.setdefault(key,len(seen)))
        assert len(seen)>sizes[-1]
        sizes.append(len(seen))
        classes = new
    return sizes

def audit(m,h):
    pool = trees(m,h)
    assert signatures(pool,m)==[count(m,i) for i in range(h+1)]
    # Use every reduced word of available transformations via BFS.
    gens = [tuple(v[i] if v[i]!=-1 else t for t,v in enumerate(pool)) for i in range(m)]
    start = tuple(range(len(pool)))
    queue, known = deque([start]), {start:0}
    while queue:
        f = queue.popleft()
        for g in gens:
            gf = tuple(g[x] for x in f)
            if gf not in known:
                known[gf]=known[f]+1
                queue.append(gf)
    assert known[(0,)*len(pool)]==m*h
    for f in known:
        power = start
        for _ in range(h):
            power = tuple(f[x] for x in power)
        assert tuple(f[x] for x in power)==power
    print(f"alphabet={m} height={h}: {len(pool)} trees, {len(known)} word maps, shortest reset={m*h}")
    if m==2 and h==2:
        # Both move. AA and BB fix. AB and BA move.
        def bits(t, n):
            if n==1:
                return tuple(x!=-1 for x in pool[t])
            return tuple(chain.from_iterable(bits(t if x==-1 else x, n-1) for x in pool[t]))
        candidates = [t for t in range(len(pool)) if bits(t,1)==(1,1)
                       and bits(t,2)==(0,1,1,0) and all(not z for z in bits(t,3))]
        # Inactive steps leave the state unchanged. AAB and BBA still move.
        assert not candidates
        candidates=[t for t in range(len(pool)) if bits(t,1)==(1,1)
                    and bits(t,2)==(0,1,1,0)]
        assert len(candidates)==1
        print("Example, triples in lex order:",list(map(int,bits(candidates[0],3))))

def explicit_witness(m,k):
    """Build a single tree for all prefixes through k. Use only needed types."""
    t=budget(m,k)
    n=m**k
    if k==0: return
    assert count(m,t-1)<n<=count(m,t)
    # Use a pool through t-1. Build exactly n payloads of height <= t.
    pool=trees(m,t-1)
    rows={v:i for i,v in enumerate(pool)}
    def add(row):
        if row not in rows:
            rows[row]=len(pool)
            pool.append(row)
        return rows[row]
    before=len(pool)
    prev=0 if t==1 else count(m,t-2)
    def fresh():
        for first in range(prev,before):
            for others in product(range(-1,before),repeat=m-1):
                yield (first,)+others
    it=fresh()
    layer=[None]*n
    for j in range(0,n,m):
        layer[j]=add(next(it))
    used={p for p in layer if p is not None}
    allowed=range(-1,before)
    def more():
        for row in product(allowed,repeat=m):
            if rows.get(row) not in used:
                yield add(row)
    extra=more()
    for j in range(n):
        if layer[j] is None: layer[j]=next(extra)
    seen=set(layer)
    assert len(seen)==n
    for _ in range(k):
        layer=[add(tuple(layer[j:j+m])) for j in range(0,len(layer),m)]
        assert len(set(layer))==len(layer) and not seen.intersection(layer)
        seen.update(layer)
    heights=[]
    for v in pool:
        heights.append(max([0]+[heights[x]+1 for x in v if x!=-1]))
    assert heights[layer[0]]==t+k
    # Independent checks by walking every input and refining output equivalence.
    classes=[0]*len(pool)
    for _ in range(t):
        ids={}
        classes=[ids.setdefault(tuple(-1 if x==-1 else classes[x] for x in v),len(ids))
                 for v in pool]
    # Continuations of length < t suffice among words at the last level.
    front=layer
    reached=set()
    for length in range(k+1):
        if length==k:
            assert len({classes[x] for x in front})==m**length
        reached.update(front)
        if length<k:
            front=[c for t0 in front for c in pool[t0]]
            assert -1 not in front
    assert reached==seen and len(reached)==sum(m**i for i in range(k+1))
    # Refine through the entire height to compare different prefix lengths.
    for _ in range(k):
        ids={}
        classes=[ids.setdefault(tuple(-1 if x==-1 else classes[x] for x in v),len(ids))
                 for v in pool]
    assert len({classes[x] for x in reached})==len(reached)

def check_comparisons():
    from fractions import Fraction
    from math import gcd
    for n in range(1,9):
        pairs=[(i,j) for i in range(n+1) for j in range(n-i+1)]
        def signature(r,s):
            weights=[r*i+s*j for i,j in pairs]
            levels={x:k for k,x in enumerate(sorted(set(weights)))}
            return tuple(levels[x] for x in weights)
        # Sums of numerators and denominators realize all intervening intervals.
        found={signature(r,s) for r in range(1,2*n+2) for s in range(1,2*n+2)}
        phi_sum=sum(gcd(i,d)==1 for d in range(1,n+1) for i in range(1,d+1))
        assert len(found)==4*phi_sum-1
        assert len(found)==2*len({Fraction(i,j) for i in range(1,n+1)
                                 for j in range(1,n+1)})+1
        print(f"through length {n}: {len(found)} comparison tables")

if __name__=="__main__":
    check_comparisons()
    for m,h in [(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)]:
        audit(m,h)
    for m in (2,3,4):
        last={2:12,3:7,4:5}[m]
        for k in range(last+1):
            explicit_witness(m,k)
        print("m =",m,"minimum heights for k = 1.."+str(last)+":",
              [k+budget(m,k) for k in range(1,last+1)])
    print("All finite checks passed.")
