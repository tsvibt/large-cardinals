# Provenance. Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/check-matching-histories.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small independent checks for matching-histories.md. Python 3, standard library."""
from collections import defaultdict
from itertools import combinations, product

def parts(xs):
    for size in range(1, len(xs)+1):
        yield from combinations(xs, size)

def match(D):
    """Common priorities. Match only binary-support bidders to constant goods."""
    M = {}
    for h in {max(x) for x in D}:
        bidders = sorted((x for x in D if max(x)==h and len(set(x))==2),
                         key=lambda x: (min(x),x))
        goods = sorted(x for x in D if max(x)<h and len(set(x))==1)
        M[h] = dict(zip(bidders, goods))
    return M

def profile(S,k,M):
    D = set(product(S,repeat=k))
    while True:
        size = len(D)
        for h in {max(x) for x in D}:
            for x,y in M[h].items():
                if x in D or y in D:
                    D.update([x,y])
        if len(D)==size:
            break
    letters = tuple(sorted(set().union(*D)))
    pos = {a:i for i,a in enumerate(letters)}
    def rename(x):
        return tuple(pos[i] for i in x)
    edges=frozenset((rename(x),rename(y)) for h in {max(x) for x in D}
                    for x,y in M[h].items() if x in D)
    return (rename(S),frozenset(map(rename,D)),edges),letters

def works(D,S,k):
    M = match(D)
    profs = defaultdict(list)
    for A in parts(S):
        data, X=profile(A,k,M)
        for B, old,Y in profs[len(A)]:
            if old!=data:
                return False
            cut = min(set(A)^set(B))
            if [x for x in X if x<cut]!=[x for x in Y if x<cut]:
                return False
        profs[len(A)].append((A,data,X))
    return True

def sharp_board(k,n):
    step=2**k-2
    A=tuple(step*i for i in range(n))
    D=set(product(A,repeat=k)) | {(i,)*k for i in range(A[-1]+1)}
    return D,A

def small():
    for N in (3,4):
        count=0
        cells=set(product(range(N),repeat=2))
        for A in combinations(range(N),3):
            base=set(product(A,repeat=2))
            free=sorted(cells-base)
            for bit in product((0,1),repeat=len(free)):
                D=base|{x for x,b in zip(free,bit) if b}
                assert not works(D,A,2)
                count+=1
        print('Exhausted',N,'letters:',count,'marked boards, no solution')
    for k,n in [(2,3),(2,6),(3,4),(4,4),(5,3),(6,3)]:
        D,A=sharp_board(k,n)
        assert works(D,A,k)
        print('Verified sharp construction',k,n,'on',1+A[-1],'letters')
    for k in [2,3,4]:
        for N in range(3,9):
            D=set(product(range(N),repeat=k))
            assert not any(works(D,A,k) for A in combinations(range(N),3))
    print('Full boards failed for all triples tested')

def ray(m):
    # One principal, m chains each of length m. Exhaust matchings by branching
    # on bidders, allowing singles and checking every blocking edge at the end.
    cells=list(product(range(m),repeat=2))
    pref={None:cells}
    for i,j in cells:
        pref[i,j]=[(i,t) for t in range(j+1,m)]+[(i,j)]
    def priority(g,x):
        return (0,0) if x==g else (1,0) if x is None else (2,x[1])
    bidders=list(pref)
    def search(pos,taken,assigned):
        if pos==len(bidders):
            for x in bidders:
                for y in pref[x]:
                    if assigned.get(x)==y: break
                    if y not in taken or priority(y,x)<priority(y,taken[y]):
                        return 0
            assert None not in assigned and all(assigned.get(x)==x for x in cells)
            return 1
        x=bidders[pos]
        count=search(pos+1,taken,assigned)
        for y in pref[x]:
            if y in taken: continue
            taken[y]=x
            assigned[x]=y
            count+=search(pos+1,taken,assigned)
            del taken[y],assigned[x]
        return count
    assert search(0,{}, {})==1
    print('Unique full stable matching for the ray example at',m)

if __name__=="__main__":
    small()
    for m in (1,2,3):
        ray(m)

def ladder(m,holes):
    # Ordinary applicants 0...m-1, plus a principal. Negative labels = extra places.
    places=list(range(-holes,m))
    pref={None:places}
    for i in range(m):
        pref[i]=[i]+[j for j in places if j<i]
    def priority(j,x):
        return (1,0) if x is None else (2,x) if x==j else (0,x)
    bidders=list(pref)
    answers=set()
    def search(pos,taken,assigned):
        if pos==len(bidders):
            for x in bidders:
                for y in pref[x]:
                    if assigned.get(x)==y: break
                    if y not in taken or priority(y,x)<priority(y,taken[y]):
                        return
            record=tuple(assigned.get(x) for x in bidders)
            answers.add(record)
            return
        x=bidders[pos]
        search(pos+1,taken,assigned)
        for y in pref[x]:
            if y in taken: continue
            taken[y]=x
            assigned[x]=y
            search(pos+1,taken,assigned)
            del taken[y],assigned[x]
    search(0,{}, {})
    if holes==0:
        assert answers=={(j,None)+tuple(i-1 if i<=j else i for i in range(1,m))
                         for j in range(m)}
    if holes==1: assert len(answers)==m+1
    if holes==2: assert answers=={(-2,)+tuple(range(m))}
    return len(answers)

if __name__=="__main__":
    for m in range(1,8):
        print('Ladder,',m,'ordinary applicants. Counts with 0, 1, 2 extra places:',
              [ladder(m,h) for h in range(3)])
