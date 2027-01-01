# Provenance. Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-stretched-probes/blocks.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for the block construction. Python 3, no dependencies."""
from itertools import product

def closure(A,B):
    seen=set(B)
    todo=list(seen)
    while todo:
        x=todo.pop()
        for y in list(seen):
            for z in (A[x][y],A[y][x]):
                if z not in seen:
                    todo.append(z)
                    seen.add(z)
    return sorted(seen)

class Table:
    def __init__(self,A,level,e,roots):
        self.A,self.level,self.e,self.roots=A,level,e,roots
        self.top=len(roots)-1
        self.act=[[level[row[r]] for r in roots] for row in A]

    def check(self,subset=None):
        A,le,e=self.A,self.level,self.e
        H=range(len(A)) if subset is None else sorted(subset)
        assert e in H and {x for x in H if le[x]==self.top}=={e}
        assert all(A[e][i]==i and A[i][e]==e for i in H)
        for i in H:
            ai=A[i]
            for j in H:
                assert ai[j] in H
                assert le[ai[j]]==self.act[i][le[j]]
                assert (ai[ai[ai[j]]]==e)==(le[i]<=le[j])
                aj,aij=A[j],A[ai[j]]
                assert all(ai[aj[k]]==aij[ai[k]] for k in H)
        return len(H)

def laver(n,gens):
    N=2**n
    A=[[0]*N for _ in range(N)]
    A[0]=list(range(N))
    for i in range(N-1,0,-1):
        x=A[i][1]=(i+1)%N
        for j in range(2,N):
            A[i][j]=A[A[i][j-1]][x]
    roots=[N-2**i for i in range(n+1)]
    H=closure(A,roots+gens)
    ids={x:i for i,x in enumerate(H)}
    T=Table([[ids[A[x][y]] for y in H] for x in H],
        [(x&-x).bit_length()-1 if x else n for x in H],ids[0],[ids[i] for i in roots])
    T.check()
    return T,ids

def expand(T,m):
    A,le,e=T.A,T.level,T.e
    N=m*T.top
    def image(x,t):
        i,j=divmod(t,m)
        return min(N,m*T.act[x][i]+j)
    # Pair with cap t. At an unaligned cap use the next base cut.
    def pair(x,t):
        if x==e: return (e,t)
        assert le[x]*m<t
        return (A[T.roots[(t+m-1)//m]][x],t)
    pairs=sorted({pair(x,t) for x in range(len(A)) for t in range(N+1)
                  if x==e or le[x]*m<t})
    idx={z:i for i,z in enumerate(pairs)}
    def start(y,s):
        return s if y==e else le[y]*m
    def mult(X,Y):
        x,t=X
        y,s=Y
        if image(x,start(y,s))>=t: return idx[e,N]
        return idx[pair(A[x][y],min(t,image(x,s)))]
    U=Table([[mult(x,y) for y in pairs] for x in pairs],
            [start(*z) for z in pairs],idx[e,N],[idx[e,i] for i in range(N+1)])
    for i,(x,t) in enumerate(pairs):
        for p in range(N+1):
            z=image(x,p)
            assert U.act[i][p]==(z if z<t else N)
    return U,lambda x,t:idx[pair(x,t)],pairs

def validate():
    for n,gens,m in [(3,[1],3),(4,[2,3],4),(5,[2,3,13,17],3)]:
        T,_=laver(n,gens)
        U,_,_=expand(T,m)
        print("base, block size, expanded:",len(T.A),m,U.check())

def partial_example():
    # Three selected rows; the family deliberately omits the 0 -> 5 -> 20 row.
    T,ids=laver(7,[2,3,121])
    U,make,_=expand(T,5)
    h,g,x=make(ids[121],13),make(ids[3],34),make(ids[2],32)
    A,F,le,N=U.A,U.act,U.level,U.top
    B=[0,2,5,6,10,13,20,34]
    H=closure(A,[U.e,h,g,x]+[U.roots[j] for j in B])
    assert len(H)==681
    assert all(F[i][le[i]]==j and F[i][j]==k for i,j,k in
               [(h,5,10),(g,10,20),(x,10,20)])
    assert sorted({le[i] for i in H if le[i]<5})==[0,2]
    # Check the induced algebra including every LD instance.
    U.check(H)
    def read(c,sc,depth):
        probes=[0,2,5,6,10,sc,20,34]
        letters=[(h,5,sc),(g,10,34),(x,10,34)]
        states={U.roots[c]}
        assert all(A[U.roots[s]][y]==y for y,_,s in letters)
        assert all(U.roots[i] in H for i in probes)
        for _ in range(depth):
            states=states|{A[u][y] for u in states for y,b,s in letters
                           if F[u][b]<N and F[u][s]==N}
        return max(F[u][p] for p in probes for u in states if F[u][p]<c)
    for sc in [13,15]:
        mc=[read(10,sc,j) for j in range(4)]
        md=[read(20,sc,j) for j in range(4)]
        print("probe after 10:",sc,"maxima at 10 and 20:",mc,md)
        assert all(F[h][r]<sc for r in mc)
        assert all(F[y][md[1]]<34 for y in (g,x))
        assert (F[x][md[2]]<34)==(sc==15)
        assert F[x][md[3]]==N
    def pool(a,b,c):
        return [i for i in H if le[i]==a and F[i][a]==b and F[i][b]==c]
    pools=[pool(0,5,10),pool(0,10,20),pool(5,10,20)]
    assert all(pools)
    for h1,g1,x1 in product(*pools):
        assert F[x1][F[A[g1][h1]][13]]==N
        assert F[A[g1][h1]][13]==18
        assert F[A[A[g1][h1]][g1]][2]==17
    print("partial family size, candidate counts:",len(H),list(map(len,pools)))

if __name__=='__main__':
    validate()
    partial_example()
