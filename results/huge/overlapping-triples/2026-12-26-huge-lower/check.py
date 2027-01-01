# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run with Python 3.9+ and assertions enabled. No dependencies."""
from itertools import product

def close(seed, images):
    out = set(seed)
    while True:
        old = out.copy()
        out.update(images(old))
        if old == out:
            return out

def classical(n):
    size = 2**n
    table = [list(range(size))] + [None]*(size-1)
    for x in range(size-1, 0, -1):
        row = [0]
        for _ in range(1, size):
            row.append(table[row[-1]][(x+1) % size])
        table[x] = row
    return lambda x,y: table[x][y]

def run():
    op = classical(5)
    c,b,e = 9,2,0
    B = close({c,b,e}, lambda A: (op(a,d) for a,d in product(A,repeat=2)))

    def U(x,y):
        return op(x,op(x,op(x,y)))
    below = lambda x,y: U(x,y)==e
    level = lambda x: (x & -x).bit_length()-1 if x else 5
    levels = sorted(set(map(level,B)))
    reps = {level(x):x for x in sorted(B)}
    def act(x,i):
        return level(op(x,reps[i]))
    mask = lambda x: tuple(t for t in map(lambda i:act(x,i),levels) if t<5)
    for x,y in product(B,repeat=2):
        assert op(e,x)==x and op(x,e)==e
        assert below(x,y) == (level(x)<=level(y))
        assert act(x,level(y))==level(op(x,y))
        for w in B:
            assert op(x,op(y,w))==op(op(x,y),op(x,w))

    p,q,r,s = 0,1,2,4
    assert (level(c),act(c,p),act(c,q))==(p,q,r)
    assert (level(b),act(b,q),act(b,r))==(q,r,s)
    z = op(b,c)
    t = act(z,q)
    assert levels[:3]==[p,q,r] and r<t<s and act(z,r)==s
    h = op(z,b)
    assert level(h)==t and act(h,t)==s
    u0 = U(reps[t+1],b)
    D = {x for x in B if level(x)>r}
    X = close({u0},lambda A: (op(a,u) for a,u in product(D,A)))
    psi = lambda u: op(op(u,c),b)
    phi = lambda u: level(psi(u))
    assert phi(u0)==t and phi(op(h,u0))==s
    assert {phi(u) for u in X} >= {t,s,5}
    for a,u in product(D,X):
        assert mask(u)==(p,r)
        assert mask(op(u,c)) == ((r,phi(u)) if phi(u)<5 else (r,))
        assert psi(op(a,u))==op(a,psi(u))
    print("Generated algebra size",len(B))
    print("u, mask(u), u*c, mask(u*c), psi(u), phi(u)")
    for u in sorted(X,key=phi):
        print(u, mask(u), op(u,c), mask(op(u,c)), psi(u), phi(u))

if __name__=='__main__':
    run()
