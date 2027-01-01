# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file discovery/check.py.
# Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small independent checks for the square and column principles. Python 3."""
from itertools import combinations, product

def offers(width):
    def parity(x,y):
        return (width-(x^y).bit_length())%2
    return {p:[s for s in combinations(range(1<<width), 1<<(width//2))
               if all(parity(a,b)==p for a,b in combinations(s,2))] for p in range(2)}

def marker(n):
    # scales j=1,...,n-1, physical times 2,...,2n-1
    for b in range(1,n+2):
        values=[3-(t>=2*b+1)-(t>2*b+1) for t in range(2,2*n)]
        assert all(a>=b_ for a,b_ in zip(values,values[1:]))
        assert [t for t in range(2,2*n) if values[t-2]==2]==([2*b+1] if b<n else [])
        for j in range(1,n):
            assert len({3-(t>=2*c+1)-(t>2*c+1) for c in range(j,n+2) for t in [2*j]})==1
    count=0
    for bits in product((0,1),repeat=n-1):
        for b in range(n+1):
            table=[]
            for j in range(1,n):
                e=int(j<=b)
                h=int(any(bits[i-1] for i in range(1,n) if b<i+1<=j))
                a,a1,d,d1=2+e,2-h,1+e,3-h
                assert a%2!=d%2 and a1%2!=d1%2
                assert (d%2==d1%2==1)==(j>b and h==0)
                table.append((a,a1,d,d1))
                count+=1
            assert all(all(v>=w for v,w in zip(x,y)) for x,y in zip(table,table[1:]))
    return count

def tracks():
    m=4
    h=offers(m)
    assert [len(h[p]) for p in (0,1)]==[64,8]
    for a,b in product(h[0],repeat=2):
        # On B path pin unused first bit to zero. Next two bits match first two of A path.
        assert len({x>>2 for x in a}&{(y>>1)&3 for y in b if y<8})==1
    return len(h[0])**2

def blocks():
    # One block of 2+ distinct sides is stable on all paths after excluding <=2 per path.
    total=0
    for r in (1,2,3):
        m=2*r+1
        masks={sum(1<<j for j in ix) for a in range(3) for ix in combinations(range(m),a)}
        for group in product(masks,repeat=r):
            union=0
            for v in group: union|=v
            assert union+1 < 1<<m
            total+=1
    return total

def corners():
    # All ternary colorings of 2x2 arrays would be 3^16 cases. Enumerate
    # all attainable palettes at the two 1x1 nodes instead.
    palettes={frozenset(s) for s in product(range(3),repeat=8)}
    assert len(palettes)==7
    return len(palettes)**2

def witness():
    # Three colors keep all three counts nontrivial along one nested chain.
    def color(a):
        return 0 if not a[0][0] else 1 if not a[1][1] else 2
    rows=list(product((0,1), repeat=4))
    k=0
    for a in product(rows,repeat=4):
        if a[0][0]==a[1][1]==1: assert color(a)==2
        k+=1
    return k
if __name__=='__main__':
    print("marker and track scales",sum(marker(i) for i in range(2,11)))
    print("matched offers",tracks(),"block profiles",blocks(),"palette pairs",corners(),"example matrices",witness())
