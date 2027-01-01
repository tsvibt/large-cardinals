# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-2/check.py in the project's private working repository.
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
    c,b,e = 25,2,0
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

    assert len(B)==28
    u = U(reps[4],b)
    w = op(u,c)
    h = op(op(b,c),b)
    H = {op(w,y) for y in B}
    assert mask(u)==(0,2) and mask(w)==(2,3)
    assert set(map(level,H))=={2,3,5}

    def encode(a):
        return op(a,u)

    for a in B:
        if level(a)>2:
            assert mask(encode(a)) == (0,2)
            for y in B:
                assert op(op(encode(a),c),y)==op(a,op(w,y))
    for v in {op(u,y) for y in B}:
        assert v==w or mask(v)==tuple(range(level(v)))
    assert [level(op(op(encode(a),c),b)) for a in (e,h)]==[3,4]
    print("28 elements. Decoder and one fixed pair of tests verified.")

    # Exact lengths to first differing levels by refining with right arguments.
    def refine(prev):
        keys = {}
        return {x: keys.setdefault((prev[x],tuple(prev[op(x,y)] for y in sorted(B))),len(keys))
                for x in sorted(B)}
    layers = [{x:level(x) for x in B}]
    while True:
        nxt = refine(layers[-1])
        if len(set(nxt.values()))==len(set(layers[-1].values())):
            break
        layers.append(nxt)
    print("Counts by length", [len(set(g.values())) for g in layers])
    checked = 0
    for x in B:
        M = mask(x)
        if not M or M==tuple(range(len(M))):
            continue
        C = M[-1]
        for y in B:
            v = op(x,y)
            assert v==e or act(v,C)==5
        high = [a for a in B if level(a)>C]
        for a,d in product(high,repeat=2):
            for n in range(1,len(layers)):
                if layers[n][a]==layers[n][d]:
                    z = layers[min(n+1,len(layers)-1)]
                    assert z[op(a,x)]==z[op(d,x)]
                    checked += 1
    print("Depth increment checks",checked)

if __name__=='__main__':
    run()
