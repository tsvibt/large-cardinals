# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-moving-extender-observations.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for moving-extender-observations.md. Python 3.10+, no packages.
Run with assertions enabled. These tests do not check the infinite proofs.
"""
from functools import cache
from itertools import combinations, product
from random import Random


def diagram(n, prefix=0, length=1):
    """The bare diagram, optionally with a fixed prefix or longer blocks."""
    p = [prefix + 2*i*length for i in range(n+1)]
    q = [a+length for a in p]
    d = q[-1]
    end = d+length
    X = {a: (a % 2 if a < prefix else
              int((a-prefix) % length % 2 == 0) ^ int(d <= a < end))
         for a in range(end+length)}
    Y = {a: (X[a] if a < d else 1-X[a]) for a in range(end)}
    S = [{a: (a if a < p[i] else a+2*length) for a in range(p[-1])}
         for i in range(n)]
    G = {a: (a if a < d else a+length) for a in Y}
    assert G[d] > max(Y) and X[d]==0 and Y[d]==1
    for U,V,H in [(X,Y,s) for s in S]+[(Y,X,G)]:
        assert sorted(H.values())==list(H.values())
        assert len(set(H.values()))==len(H)
        assert all(U[a]==V[b] for a,b in H.items())
    for i,s in enumerate(S):
        assert min(z for z in s if s[z]!=z)==p[i]
        for j in range(n):
            assert s[p[j]]==p[j+(j>=i)] and s[q[j]]==q[j+(j>=i)]
        for j in range(i,n-1):
            for z in s:
                assert s.get(S[j][z])==S[j+1].get(s[z])
    a=q[0]
    for _ in range(n):
        a=S[0][a]
    assert a==d
    return X,Y,S,G


def slides(n):
    """Cover all subset placements, and verify all adjacent moves."""
    arrows=[tuple(j+(j>=i) for j in range(n)) for i in range(n+1)]
    count=0
    for k in range(1,n+1):
        for a in combinations(range(n+1),k):
            assert any(set(a)<=set(z) for z in arrows)
            for i in range(n):
                if i not in a or i+1 in a:
                    continue
                source=tuple(arrows[i+1].index(z) for z in a)
                assert i in source
                assert tuple(arrows[i][s] for s in source)==tuple(z+(z==i) for z in a)
                assert all(arrows[i][z]==arrows[i+1][z] for z in range(min(source)))
                count+=1
    return count


def unary_one(bits,mask):
    # Patterns: two current bits, two witness bits, then "self" or one
    # of two bits at a strictly earlier reply, giving twelve possibilities.
    seen={}
    ans={}
    for a,c in bits.items():
        v=min((x for k,x in seen.items() if mask & (1<<(6*c+k))),default=a)
        ans[a]=v
        seen.setdefault(3*c+(2 if v==a else bits[v]),a)
    return ans


def pattern(bits,w):
    rank={a:i for i,a in enumerate(sorted(set(w)))}
    return tuple((rank[a],bits[a]) for a in w)


def check_unary():
    n=2
    k=2*n
    length=k*(k+k*(k+2)+1)
    X,Y,S,G=diagram(n,prefix=length)
    def test(A,B):
        for U,V,H in [(A,B,s) for s in S]+[(B,A,G)]:
            assert all(H[U[i]]==V[j] for i,j in H.items())
    def passes(prefix):
        A,B,arrows,back=diagram(n,prefix=prefix)
        for mask in range(4096):
            a,b=unary_one(A,mask),unary_one(B,mask)
            for U,V,H in [(a,b,s) for s in arrows]+[(b,a,back)]:
                if any(H[U[i]]!=V[j] for i,j in H.items()):
                    return False
        return True
    assert [passes(m) for m in range(4)]==[False,False,False,True]
    print('First working alternating prefix for r=t=1, n=2, in this family: 3.')
    for mask in range(4096):
        test(unary_one(X,mask),unary_one(Y,mask))
    # Further samples with two witnesses, using arbitrary pattern sets.
    rng=Random(1007)
    def run(bits,P):
        f={}
        for a in bits:
            found=False
            for b,c in product(range(a),repeat=2):
                pat=pattern(bits,(a,b,c,f[b],f[c]))
                if pat not in P:
                    P[pat]=rng.randrange(4)==0
                if P[pat]:
                    found=True
                    break
            f[a]=b if found else a
        return f
    for _ in range(25):
        P={}
        test(run(X,P),run(Y,P))
    print('Verified 4096 single-witness unary rules and 25 two-witness samples.')


def check_blocks():
    # Test every individual pattern on the specified current rows in the
    # no-reply control, with r=2 and t=1. Four extra slots per gap suffice
    # for two new entries. Restrict current offsets to 0,1 in blocks of 8.
    n,L=3,8
    X,Y,S,G=diagram(n,prefix=L,length=L)
    @cache
    def profile(which,x,y):
        bits=(X,Y)[which]
        out={}
        for u,v in product(range(max(x,y)),repeat=2):
            k=pattern(bits,(x,y,u,v))
            out.setdefault(k,u)
        return out
    count=0
    for a,b,H in [(0,1,s) for s in S]+[(1,0,G)]:
        for x,y in product([t for t in H if t%L<=1],repeat=2):
            raw=profile(a,x,y)
            assert {k:H[z] for k,z in raw.items()}==profile(b,H[x],H[y])
            count+=1
    print('Verified all nonrecursive two-entry pattern profiles for',count,'row images.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for n in range(2,15):
        diagram(n)
    print('Checked shifts through n=14 and',sum(slides(n) for n in range(2,13)),'adjacent slides.')
    check_unary()
    check_blocks()
