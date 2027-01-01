# Provenance. Imported 2026-12-31. Source: local working notes of the Codex sessions, file swaps/check.py.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite regression checks for the Greedy Words cycle argument. No dependencies."""
from itertools import product

def matchings(points):
    if not points:
        yield frozenset()
        return
    a,*tail=points
    yield from matchings(tail)
    for i,b in enumerate(tail):
        for sub in matchings(tail[:i]+tail[i+1:]):
            yield sub | {(a,b)}

def test(k,n):
    # Distinct low anchors and a common higher one. Include non-minimal anchors.
    count=systems=0
    for system in product(*(list(matchings(list(range(i)))) for i in range(n))):
        systems+=1
        def D(a,b,c):
            return a==b or b==c or a==c or (min(b,c),max(b,c)) in system[a]
        anchors=list(range(n-k-1,n-1))
        top=n-1
        for x in product(range(n),repeat=k):
            passes=all(D(p,a,b) and D(a,top,b)
                       for p,a,b in zip(anchors,x,x[1:]+x[:1]))
            assert passes==(len(set(x))==1)
            count+=1
    print(k,n,systems,count)

if __name__=='__main__':
    test(3,4)
    test(3,5)
    test(4,5)

def disjoint():
    from itertools import combinations
    edges=list(combinations(range(4),2))
    # Six labels 12..17 swap disjoint pairs 0..11. Add an untouched point 18.
    hits=0
    for x in product(range(19),repeat=4):
        if all(x[i]==x[j] or (12+s) in (x[i],x[j]) or
               {x[i],x[j]}=={2*s,2*s+1} for s,(i,j) in enumerate(edges)):
            assert len(set(x))==1
            hits+=1
    assert hits==19
    print('K4',19**4,hits)
    for h in range(3,8):
        edges=[(i+a,(i+1)%h+a) for a in (0,h) for i in range(h)]
        edges.extend((i,i+h) for i in range(h))
        c=min(sum(((m>>x)^(m>>y))&1 for x,y in edges) for m in range(1,(1<<(2*h))-1))
        assert c==3
        print('prism',2*h,c)

if __name__=='__main__':
    disjoint()
