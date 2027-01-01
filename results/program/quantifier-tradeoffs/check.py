# Provenance. Imported 2026-12-31. Source: branch cardinals/quantifiers-and-simple-matrices, commit 027c76eb8746, path jobs/2026-12-30-quantifier-tradeoffs/check.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local tests only. Run with Python 3.10+ and assertions enabled."""
from itertools import combinations, product

def laver(n):
    # Residues modulo n, e = 0. Fill rows in descending order.
    table = [list(range(n))] + [[0] * n for _ in range(n-1)]
    for x in reversed(range(1,n)):
        table[x][1] = (x+1) % n
        for y in range(1,n-1):
            v = table[x][y]
            assert v == 0 or v > x
            table[x][y+1] = table[v][(x+1)%n]
    return table

def check_f():
    A = [0] + list(range(2,32))
    T = laver(32)
    level = lambda x: (x & -x).bit_length()-1 if x else 5
    for x, y in product(A,repeat=2):
        assert T[x][y] in A
        assert (T[x][T[x][T[x][y]]] == 0) == (level(x)<=level(y))
        for z in A:
            assert T[x][T[y][z]] == T[T[x][y]][T[x][z]]
    def action(x,i):
        outputs = {level(T[x][y]) for y in A if level(y)==i}
        assert len(outputs)==1
        return outputs.pop()
    rows = {tuple(action(x,i) for i in range(6)) for x in A}
    # Track all factors of each composite by union across representing words.
    paths = {r:{r} for r in rows}
    while True:
        old = sum(map(len,paths.values()))
        for w in list(paths):
            for r in rows:
                v = tuple(r[i] for i in w)
                paths.setdefault(v,set()).update(paths[w] | {r})
        if old == sum(map(len,paths.values())):
            break
    hits = 0
    for a,b,c,d in combinations(range(5),4):
        found = False
        for w, factors in paths.items():
            if a < w[a] <= b and w[b]<=c and w[c-1]<d:
                found = True
                for q in factors:
                    if q[a] != a:
                        assert next(i for i in range(6) if q[i]!=i)==a
                        assert (q[a],q[b])==(b,c) and q[c-1]<d
                        hits += 1
        if (a,b,c,d)==(0,1,2,4):
            assert found
    print("F: rows, composite actions, moving-factor checks",len(rows),len(paths),hits)

def count(x,y,t):
    if t<2: return 4
    first = next((i for i in range(2,t//2+2) if x >> (2*i-3)&1),10**9)
    return (2 if t<=2*first-1 else 1) if y&1 else (3 if t<2*first-1 else 2)

def palette(x,y,t):
    a = [0,1,2,3]
    for u in range(t):
        j = ((x>>u)&1)+2*((y>>u)&1)
        a = [a[(j+i)%len(a)] for i in range(count(x,y,u+1))]
    return a

def check_rw():
    checks = 0
    for t in range(7):
        for x,y in product(range(1<<t),repeat=2):
            a = palette(x,y,t)
            kids = [palette(x+(i<<t),y+(j<<t),t+1) for i,j in product(range(2),repeat=2)]
            assert kids[0][0]==a[0]
            assert set(a)=={b[0] for b in kids}
            assert all(set(b)<=set(a) for b in kids)
            checks+=1
    print("RW: prefix palettes checked",checks)
    # In Odd, even positions on the first row can be chosen freely.
    # Try both L/R choices for a representative of each possible marker.
    cases = 0
    for n in range(2,14):
        for p in (0,1):
            def good(x,y):
                return {t for t in range(1,2*n) if t%2==p==count(x,y,t)%2}
            xs = [1<<(2*i-3) for i in range(2,n+1)]
            if p==0:
                for x in xs+[0]:
                    assert not good(x,0)&good(x,1)
                    cases+=1
            else:
                for bits in product(range(2),repeat=len(xs)):
                    outcomes = [good(x,y) for x,y in zip(xs,bits)]
                    assert any(not s for s in outcomes) or any(not s&t for s,t in combinations(outcomes,2))
                    cases+=1
    print("RW: marker configurations checked",cases)

if __name__ == "__main__":
    check_f()
    check_rw()
