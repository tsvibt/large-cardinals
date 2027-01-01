# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/check_maxima.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local tests for Maxima.md. Run with Python 3 and assertions enabled."""
from itertools import combinations, product

def cut(A, h):
    return A & ((1 << h) - 1)

def join(A, B):
    x = A ^ B
    return A if A & (x & -x) else B

def setcode(*items):
    return sum(1 << (i-1) for i in items)

def third(A):
    for _ in range(2):
        A &= A-1
    return (A & -A).bit_length()

def check_identity(n=8):
    # Compare the two maxima with the direct implication about the last mark.
    count = 0
    for U,T,h in product(range(2**n), range(2**n), range(1,n+1)):
        m = cut(U,h).bit_count()
        large = cut(T,h)
        small = cut(T,m)
        beats = large != U and join(large,U)==large
        assert (join(small,U)==join(large,U)) == (not beats or large.bit_length()<=m)
        assert join(large,U)==(large if beats else U)
        count += 1
    return count

def check_codes():
    pairs = pins = 0
    for d,extra in product(range(1,4),[0,1]):
        D = d+8
        N = 4
        n = D*N
        r = d+extra
        fallback = (1 << n)-(1 << r)
        codes = []
        for g,i,j in product(range(1,d+1),range(N),range(N)):
            header = setcode(g,d+2+i,d+4+i+j+((d+i)%2))
            assert third(header)%2==j%2
            for P in range(1<<N):
                if cut(P,max(i,j)):
                    continue
                tail = setcode(*(D*t for t in range(1,N+1) if cut(P,t)!=cut(P,t-1)))
                if tail:
                    assert header.bit_length() < (tail & -tail).bit_length()
                codes.append(((g,i,j),P,header|tail))
        if extra:
            header = setcode(d+1,d+2,d+3)
            assert third(header)%2 != third(fallback)%2
            for P in range(1<<N):
                tail = setcode(*(D*t for t in range(1,N+1) if cut(P,t)!=cut(P,t-1)))
                codes.append(((d+1,0,0),P,header|tail))
        codes.append(((d+2,0,0),(1<<N)-1,fallback))
        for a,P,U in codes:
            for h in range(4,n+1):
                m = cut(U,h).bit_count()
                if m<4:
                    continue
                assert m<h
                # The dense input forces the full output U.
                assert join(U,cut(fallback,h))==join(U,cut(fallback,m))==U
                for t in range(4,h+1):
                    T = setcode(1,2,t)
                    assert join(U,cut(T,h))==T
                    assert (join(U,cut(T,m))==T)==(t<=m)
                    pins += 1
                for b,Q,V in codes:
                    if b<a:
                        assert join(U,cut(V,h))==cut(V,h)!=U
                    if b==a:
                        R,W = cut(P,h//D),cut(Q,h//D)
                        assert (join(U,cut(V,h))!=U)==(join(R,W)!=R)
                    pairs += 1
    return pairs,pins

def check_reserve():
    count=0
    for k,d in product(range(1,41),range(1,11)):
        D=d+8
        width=1+k*(D+k+1)
        p=k
        H=width
        cost=1
        for j in range(k):
            assert H>=D*p and H-3>p
            cost += 1+j+D
            H+=D
            assert H//D>p
            p=H//D
        assert cost<=width
        count+=1
    return count

def check_extremal():
    # Boolean maps on three inputs. Four pairwise inconsistent two-entry
    # maps must split the eight total maps exactly. Every such partition
    # is found by selecting whole remaining cylinders successively.
    space=list(product(range(2),repeat=3))
    cells={}
    for I in combinations(range(3),2):
        for V in product(range(2),repeat=2):
            P=tuple(zip(I,V))
            cells[P]={x for x in space if all(x[i]==v for i,v in P)}
    checked=0
    for fam in combinations(cells,4):
        if any(cells[P]&cells[Q] for P,Q in combinations(fam,2)):
            continue
        assert len(set().union(*(cells[P] for P in fam)))==len(space)
        for x in space:
            known={}
            for _ in range(2):
                P=next(p for p in fam if all(known.get(i,v)==v for i,v in p))
                known.update((i,x[i]) for i,v in P)
                if all(known[i]==v for i,v in P):
                    break
            assert any(all(known.get(i)==v for i,v in P) for P in fam)
            checked+=1
    return checked

def check_exact_rows():
    """All pivotal levels for the y=x obstruction, including short horizons."""
    count=0
    for n in range(4,65):
        B = ((1<<n)-1) & ~15
        base = setcode(1,3,4)
        possible={}
        for t in range(5,n+2):
            U0 = base | (((1<<n)-1)^((1<<(t-1))-1))
            U1 = (1<<(t-1))-3
            clock=setcode(1,2,t) if t<=n else None
            def valid(U,T,h):
                m=cut(U,h).bit_count()
                return m>=4 and join(U,cut(T,m))==join(U,cut(T,h))
            for h in range(1,n+1):
                assert not valid(U0,B,h) or (clock is not None and not valid(U1,clock,h))
                if valid(B,U0,h):
                    assert h<t
                if valid(B,U1,h):
                    assert h>=t+3
                count+=1
            possible[t]=({h for h in range(1,n+1) if valid(B,U0,h)},
                         {h for h in range(1,n+1) if valid(B,U1,h)})
        assert not possible[5][0] and not possible[n+1][1]
        for t in range(5,n+1):
            assert possible[t][1].isdisjoint(possible[t+1][0])
    return count

if __name__=='__main__':
    print("maximum identity",check_identity())
    print("code pairs, clocks",check_codes())
    print("reserves",check_reserve())
    print("extremal family inputs",check_extremal())
    print("same-row obstruction",check_exact_rows())
