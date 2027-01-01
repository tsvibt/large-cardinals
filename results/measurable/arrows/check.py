# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/check.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small exhaustive checks for the finite prefix problem. Run python3 check.py."""
from itertools import combinations, product

def bits(mask, n):
    return [j for j in range(1,n+1) if mask & (1 << (j-1))]

def delta(x, y):
    return ((x^y)&-(x^y)).bit_length() if x!=y else 10**6

def split(x,y):
    return (delta(x,y)+1)//2

def restrict(S, h):
    return S & ((1<<h)-1)

def first_better(T,S,h):
    w=restrict(T^S,h)
    return bool(T & (w&-w))

def good(f,b,p,h):
    level=3
    for x,(y,S) in f.items():
        R=bits(S,h)
        if split(x,y)<=h or len(R)<=level or (R[2]-R[1])%2!=p:
            return False
        for (z,T),r in b.items():
            if split(x,z)>h and first_better(T,S,h) and not (max(bits(T,h))==r<len(R)):
                return False
    return True

def clique_check():
    # All size-four subsets for n=2, both parities. Check all split requests.
    counts=[]
    for p in [0,1]:
        count=0
        for C in combinations(range(16),4):
            if any(delta(x,y)%2!=p for x,y in combinations(C,2)):
                continue
            count+=1
            for x in C:
                assert {split(x,y) for y in C if x!=y}=={1,2}
        counts.append(count)
    assert counts==[8,64],counts
    return counts

def check_lift():
    # Collapse two pins on each side. Try all added tails and lower labels.
    count=0
    m=5
    for S,T,r,h in product(range(32),range(32),range(1,6),range(1,6)):
        f0={0:(0,S)}
        b0={(0,T):r}
        for p in [0,1]:
            if not good(f0,b0,p,h):
                continue
            x1=1<<(2*m+(1-p))
            for y,z,w,a,c,e in product(range(4),range(4),range(4),range(2),range(2),range(2)):
                f={x:(y<<(2*m),S+(a<<m)) for x in [0,x1]}
                b={(z<<(2*m),T+(c<<m)):r,(w<<(2*m),T+(e<<m)):r}
                assert good(f,b,p,h)
                count+=1
    return count

def check_codec():
    # Use one through three grids, with or without the extra A entry. Include all legal tails, empty or not.
    count=0
    for d,plus in product([1,2,3],[False,True]):
        D=d+6
        m=4
        n=m*D
        C=[]
        for g,i,j in product(range(1,d+1),range(m),range(m)):
            for mask in range(1<<m):
                if not all(t>max(i,j) for t in bits(mask,m)): continue
                H=[g,d+2+i,d+4+i+j]
                C.append(((g,i,j),mask,H,j%2))
        if plus:
            for mask in range(1<<m):
                C.append(((d+1,0,0),mask,[d+1,d+2,d+4],0))
        def encode(H,M):
            return sum(1<<(i-1) for i in H+[t*D for t in bits(M,m)])
        rows=[]
        for key,mask,H,p in C:
            S=encode(H,mask)
            assert bits(S,n)[:3]==H
            assert (H[2]-H[1])%2==p
            rows.append((key,mask,S))
        z=d+int(plus)
        rows.append(((d+2,0,0),(1<<m)-1,(1<<n)-(1<<z)))
        for _,_,S in rows:
            for h in range(4,n+1):
                clock=3+(1<<(h-1))
                assert first_better(clock,S,h)
                assert bits(clock,h)[-1]==h
                assert len(bits(clock,h))==3
        for (i,P,S),(j,Q,T) in product(rows,repeat=2):
            for h in range(1,n+1):
                q=h//D
                if i==j:
                    assert first_better(T,S,h)==first_better(Q,P,q)
                if j<i and restrict(S,h).bit_count()>=4:
                    assert first_better(T,S,h)
                if i!=(d+2,0,0) and restrict(S,h).bit_count()>3:
                    assert restrict(S,h).bit_count()==3+restrict(P,q).bit_count()
                count+=1
    return count

def check_budgets():
    count=0
    for D,k in product(range(6,15),range(1,16)):
        h=4
        queries=1
        # From the least admissible level, make the least possible progress.
        for _ in range(D*k):
            h+=1
            queries+=1
        for _ in range(k):
            old=h
            p=old//D
            queries+=1+k  # new pin and clocks at the old level
            for _ in range(D):
                h+=1
                queries+=1
            assert h//D>p and (old+1)-3>p
        assert queries<=1+(2*D+1+k)*k
        count+=1
    return count

def check_partitions():
    # Exhaustive three-bit subcube partitions. Verify the greedy search on every input.
    m=3
    cube=set(product(range(2),repeat=m))
    patches={}
    for a in product([-1,0,1],repeat=m):
        P=tuple((i,c) for i,c in enumerate(a) if c!=-1)
        patches[P]={x for x in cube if all(x[i]==c for i,c in P)}
    def covers(left):
        if not left:
            yield ()
            return
        x=min(left)
        for P,A in patches.items():
            if x in A and A<=left:
                for tail in covers(left-A):
                    yield (P,)+tail
    count=0
    for ps in covers(cube):
        b=max(map(len,ps))
        for x in cube:
            assigned={}
            for _ in range(b):
                P=next(P for P in ps if all(assigned.get(i,c)==c for i,c in P))
                for i,c in P: assigned[i]=x[i]
                if all(assigned[i]==c for i,c in P): break
            assert any(all(assigned.get(i)==c for i,c in P) for P in ps)
            assert len(assigned)<=b*b
            count+=1
    return count


if __name__=="__main__":
    print("cliques",clique_check())
    print("projected pins",check_lift())
    print("encoding",check_codec())
    print("budgets",check_budgets())
    print("partition inputs",check_partitions())
