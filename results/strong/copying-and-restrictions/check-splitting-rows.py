# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-splitting-rows.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite regressions for Splitting rows. Python 3.10+, no libraries required.
Labels use rationals, up to order isomorphism. No claim of a formal proof.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import inf

def block(blocks, x):
    return next((p for p, r in blocks if p <= x < r), None)

def addresses(letters, blocks):
    return [(a,b) for a in sorted(letters) if block(blocks,a) is not None
            for b in sorted(letters) if b <= a]

def check(state):
    A, blocks, rows = state
    assert all(p in A and (r in A or r==inf) and p<r for p,r in blocks)
    assert all(r<s for (_,r),(s,_) in zip(blocks,blocks[1:]))
    assert rows.keys() <= set(addresses(A,blocks))
    starts = {u:block(blocks,u[0]) for u in rows}
    for u,f in rows.items():
        p = starts[u]
        assert f.keys() <= A and set(f.values()) <= A and f[p] > u[0]
        assert all(f[x] >= x and (x>=p or f[x]==x) for x in f)
        ys = [f[x] for x in sorted(f)]
        assert all(y<z for y,z in zip(ys,ys[1:]))
    for u,v in combinations(sorted(rows),2):
        p,q = starts[u],starts[v]
        f,g = rows[u],rows[v]
        assert f[p] < g[q] and f.get(g[q],g[q]) == g[q]
        if p==q:
            assert all(f[x]<=g[x] for x in f.keys() & g.keys())
        else:
            assert f.get(q,q)==q
            for x in f.keys() & g.keys():
                if g[x] in f and f[x] in g:
                    assert f[g[x]]==g[f[x]]
    return state

def fill(state,table):
    A, blocks, old = state
    assert set(table)==set(addresses(A,blocks))
    assert all(f.keys()==A for f in table.values())
    assert all(f.items()<=table[u].items() for u,f in old.items())
    return check((A | {v for f in table.values() for v in f.values()},blocks,table))

def jump(state,u,e):
    A, blocks, rows = state
    p = block(blocks,u[0])
    assert e.keys()==A and rows[u].items()<=e.items()
    new = A | set(e.values())
    check((new,blocks,{**rows,u:e}))
    spans = [(e[x],e[y] if y!=inf else inf) for x,y in blocks]
    if p<u[0]:
        spans.append((p,u[0]))
    out = {v:f.copy() for v,f in rows.items() if v[0]<u[0]}
    for (x,y),f in rows.items():
        g = out.setdefault((e[x],e[y]),{})
        for a,b in f.items():
            assert g.setdefault(e[a],e[b])==e[b]
    return check((new,sorted(spans),out)),(e[u[0]],e[u[1]])

def interpolate(state):
    """Fill the two small post-split examples. Put new heads between old
    prescribed ranges. In each row clamp an increasing sequence up to x."""
    A, blocks, rows = state
    slots = addresses(A,blocks)
    table = {}
    last = -1
    for i,u in enumerate(slots):
        p = block(blocks,u[0])
        low = max(last,u[0],p)
        high = min((rows[v][block(blocks,v[0])] for v in slots[i+1:] if v in rows),
                   default=max(A)+10+low)
        high = min(high, min((q for q,r in blocks if q>p),default=inf))
        assert low<high
        pins = {x:y for x,y in rows.get(u,{}).items() if x>=p and x<y}
        f = {x:x for x in A if x<p}
        xs = [x for x in sorted(A) if x>=p]
        last_y = low
        for x in xs:
            ceiling = min((y for a,y in pins.items() if a>x),default=high)
            val = pins.get(x,(Q(last_y)+Q(ceiling))/2)
            assert last_y<val<ceiling
            f[x]=max(x,val)
            last_y=val
        table[u]=f
        last=last_y
    return fill(state,table)

def tiny():
    start=({0},[(0,inf)],{})
    A=fill(start,{(0,0):{0:1}})
    assert set(A[2])=={(0,0)}
    B,cut=jump(A,(0,0),{0:1,1:3})
    C=fill(B,{(1,0):{0:0,1:2,3:3}, (1,1):{0:0,1:3,3:4},
              (3,0):{0:0,1:5,3:6}, (3,1):{0:0,1:7,3:8},
              (3,3):{0:0,1:9,3:10}})
    assert [u for u in C[2] if u<cut]==[(1,0)]
    D,cut=jump(C,(1,0),{x:({1:2,2:Q(5,2)}.get(x,x)) for x in C[0]})
    E=interpolate(D)
    assert not [u for u in E[2] if u<cut]
    print("n=1: complete winning tree, exactly two moves. Final fill:",
          len(E[0]),"letters,",len(E[2]),"rows.")
    # A nonempty retained prefix after two fills. Check the first refill.
    F=fill(A,{(0,0):{0:1,1:2}, (1,0):{0:3,1:4},(1,1):{0:5,1:6}})
    e=dict(enumerate([3,4,Q(17,4),Q(9,2),Q(19,4),5,6]))
    G,cut=jump(F,(1,0),e)
    assert G[1]==[(0,1),(3,inf)] and cut==(4,3)
    H=interpolate(G)
    assert H[2][(0,0)][1]==2
    assert all(3<H[2][(3,b)][3]<4 for b in G[0] if b<3)
    print("Prefix split checked through one refill:",len(H[2]),"rows.")

# Cantor terms are tuples of descending exponents. Python tuple order is
# exactly the lex comparison of this representation, including the empty tuple.
def numeral(x,b):
    r=[]
    i=0
    while x:
        x,d=divmod(x,b)
        if d:
            r.extend([numeral(i,b)]*d)
        i+=1
    return tuple(reversed(r))

def value(t,b):
    return sum(b**value(x,b) for x in t)

def depth(t):
    return max([0]+[i+1+depth(x) for i,x in enumerate(t)])

def padded(t,r,k,l):
    zero=()
    one=(zero,)
    two=(zero,zero)
    return tuple(x if x and x[0] else (zero,)*3+x for x in t)+(two,)*r+(one,)*k+(zero,)*l

def arithmetic():
    count=0
    for b in range(2,8):
        terms=[numeral(j,b) for j in range(500)]
        for j,t in enumerate(terms):
            assert value(t,b)==j and depth(t)<=j
            if j:
                assert terms[j-1]<t
                # Borrow at the last exponent, expanding only modest values.
                if value(t,b+1)<10000:
                    nxt=numeral(value(t,b+1)-1,b+1)
                    assert nxt<t and padded(nxt,4,7,5)<padded(t,0,0,0)
                    count+=1
    print(count,"base changes and resets checked.")
    # A bounded sample of the counter phase. Check the three substitution
    # cases without attempting the huge run. Finite integer counters encode
    # the coefficients in the suffix.
    for s in range(400):
        for r,k,l in [(3,0,0),(2,s+1,0),(0,0,s+1),(1,3,1)]:
            nxt=(r,k,l-1) if l else ((r,k-1,s+4) if k else (r-1,s+4,0))
            t=numeral(13,2)
            assert padded(t,*nxt)<padded(t,r,k,l)
            assert depth(padded(t,*nxt))<=3*(s+1)+3*13+20
    print("1600 within-phase counter comparisons checked.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tiny()
    arithmetic()
