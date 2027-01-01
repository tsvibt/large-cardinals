# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-strict-overlap/overlaps.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite local checks for the endpoint transfer and the cut on continuations."""
from collections import Counter, defaultdict

def check(n):
    N=1<<n
    def val(i): return (i&-i).bit_length()-1 if i else n
    # Only store one period of each classical row.
    rows=[None]*N
    def mul(i,j):
        if not i: return j
        r=rows[i]
        return r[(j-1)&(len(r)-1)]
    for i in range(N-1,0,-1):
        j=(i+1)%N
        r=[j]
        while r[-1]:
            assert r[-1]>i
            r.append(mul(r[-1],j))
        assert len(r)&(len(r)-1)==0
        rows[i]=r
    def root(i): return N-(1<<i)
    def cut(i,y): return mul(root(i),y)
    F=[[val(mul(x,root(i))) for i in range(n+1)] for x in range(N)]
    triples=[]
    ends=defaultdict(list)
    by_start=defaultdict(list)
    for x in range(N):
        a=val(x)
        b=F[x][a]
        f=F[x][b]
        if F[x][f]==n:
            if f<n:
                triples.append((x,a,b,f))
                ends[f].append((x,a,b))
                by_start[a].append((x,b,f))
    stats=Counter()
    # Check the outer lift separately. Its action on the product with
    # a sample of right letters is exactly clipping at the lower of two cuts.
    for g,a,b,t in triples:
        for T,f,s in by_start[t]:
            G=cut(s,mul(T,g))
            assert val(G)==a and F[G][a]==b and F[G][b]==f and cut(s,G)==G
            for c in [f]+list(range(b+1,t)):
                L=t if c==f else c
                R=cut(c,G)
                for h in range(0,N,max(1,N//16)):
                    lhs=F[mul(R,h)]
                    assert lhs==F[cut(L,mul(g,h))], (g,T,h,c,L,lhs)
                    stats['outer']+=1
    for T,t,w,s in triples:
        if not ends[t]: continue
        for G,a,b,f in triples:
            if not b<=w: continue
            for c in range(b+1,f+1):
                U=cut(c,G)
                r=mul(U,T)
                if b==w:
                    k=F[G][t]
                    if k>=c: continue
                    assert val(r)==k and mul(r,r)==0
                else:
                    if t<=b: continue
                    assert r==0
                for h,u,v in ends[t]:
                    if v>=b: continue
                    H=cut(s,mul(T,h))
                    R=mul(U,H)
                    assert R==cut(c,mul(G,H))
                    assert F[H][u]==v and F[H][v]==w
                    if b==w:
                        assert mul(r,R)==R
                        assert all(i<k or i==n for i in F[R])
                        stats["match"]+=1
                    else:
                        assert R==mul(U,h)
                        stats["strict"]+=1
    print(n,stats)

if __name__=="__main__":
    for n in range(7,11): check(n)
