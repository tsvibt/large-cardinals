# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-6/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Dyadic arrows and the tables to exponent 4. See the README for run options."""
import sys
from functools import lru_cache

class Table:
    def __init__(self, r):
        self.r = r
        self.d = [r+1]  # 0 is the identity, r+1 the invisible level
    def add(self, level):
        self.d.append(level)
        return len(self.d)-1
    def build(self, op):
        self.S = range(len(self.d))
        self.M = [[op(x,y) for y in self.S] for x in self.S]
    def __call__(self,x,y):
        return self.M[x][y]
    def comp(self,a,b):
        while a and b:
            a,b = self(a,b),a
        return a or b
    def verify(self):
        d, K, M, j, r, S = self.d,self.K,self.M,self.j,self.r,self.S
        assert list(map(d.__getitem__,K)) == list(range(r+2))
        assert d.count(r)==1 and K[-1]==0 and d[j]==0
        for x in S:
            f=M[x]
            assert f[0]==0 and M[0][x]==x
            assert M[j][x]==(K[r] if d[x]==0 else 0)
            if x:
                assert f[j]==K[d[f[K[0]]]]
            if d[x]==0:
                assert M[K[d[f[K[0]]]]][x]==K[0]
            for y in S:
                assert f[K[d[y]]]==K[d[f[y]]]
                assert (f[f[f[y]]]==0)==(d[x]<=d[y])
                if x==K[d[x]]:
                    assert M[x][y]==f[f[f[y]]]
        if '--python' in sys.argv:
            for x in S:
                f=M[x]
                for y in S:
                    g,fg=M[y],M[f[y]]
                    assert all(f[g[z]]==fg[f[z]] for z in S)
        else:
            import numpy as np
            matrix=np.asarray(M,dtype=np.int32)
            for f in matrix:
                assert np.array_equal(f[matrix],matrix[f[:,None],f])
        print('width',r+1,'labels',len(S),'LD triples',len(S)**3)
    def triples(self):
        return {(self.d[x],self.d[self(x,x)],self.d[self(x,self(x,x))])
                for x in self.S if self(x,self(x,x))}
    def reduced_size(self):
        colors=self.d[:]
        while True:
            keys={}
            new=[]
            for x in self.S:
                key=(colors[x],tuple((colors[self(x,y)],colors[self(y,x)]) for y in self.S))
                new.append(keys.setdefault(key,len(keys)))
            if new==colors:
                return len(keys)
            colors=new

def base(n):
    A=Table(n-1)
    for x in range(1,2**n):
        A.add((x&-x).bit_length()-1)
    rows=[list(range(2**n))]+[None]*(2**n-1)
    def op(x,y):
        return rows[x][y%len(rows[x])]
    for x in range(2**n-1,0,-1):
        row=[0]
        z=(x+1)%(2**n)
        while z:
            row.append(z)
            z=op(z,x+1)
        rows[x]=row
    A.build(op)
    A.K=[2**n-2**i for i in range(n+1)]
    A.j=2**(n-1)-1
    A.verify()
    return A

def double(B):
    r=B.r
    C=Table(2*r)
    u=B.K[r]
    J={0:0}
    rho={0:0}
    for a in B.S[1:]:
        J[a]=C.add(r+B.d[a])
        rho[J[a]]=u if B.d[a]==0 else 0
    I={}
    for t in [0]+B.K[:-1]:
        I[t,0]=0
        I[t,u]=J[t]
        for a in B.S:
            if B.d[a]>=r:
                continue
            b=B(u,a)
            if t and a==b:
                I[t,a]=I[0,b]
            elif t or a==b:
                z=I[t,a]=C.add(B.d[a])
                rho[z]=a if t==B.K[0] else b
        if not t:
            for a in B.S:
                if B.d[a]<r:
                    I[0,a]=I[0,B(u,a)]
    C.K=[I[0,c] for c in B.K[:r]]+[J[c] for c in B.K]
    C.j=I[u,B.j]
    X={B.j:C.j,B.K[0]:C.K[0]}
    for h in B.S:
        if h not in X:
            X[h]=C.add(0)
            rho[X[h]]=B.j if B.d[h]>0 else B.K[0]
    H={z:p for p,z in J.items()}
    low={}
    action={}
    for (t,a),z in I.items():
        if z not in H:
            low[z]=[I[t,B(a,y)] for y in B.S]
            action[z]=[I[B(p,t),a] for p in B.S]
    for h,z in X.items():
        l=[J[B(h,y)] for y in B.S]
        v=[X[B.comp(p,h)] for p in B.S]
        assert low.setdefault(z,l)==l and action.setdefault(z,v)==v
    def op(x,y):
        if x in H:
            p=H[x]
            return J[B(p,H[y])] if y in H else action[y][p]
        return low[x][rho[y]]
    C.build(op)
    C.B,C.J,C.I,C.X,C.rho,C.H,C.low=B,J,I,X,rho,H,low
    for x in C.S:
        for y in C.S:
            assert rho[C(x,y)]==B(rho[x],rho[y])
    return C

def ident(i):
    return tuple(range(i+1))
def up(n,f):
    return tuple(range(n))+low(n,f)
def low(n,f):
    return tuple(n+i for i in f)
def comp(f,g):
    return tuple(f[i] for i in g)
def E(f,i):
    return f[:-1]+(i,)
def crit(f):
    return next((k for k,j in enumerate(f) if k!=j),len(f))

def build(n):
    if n==1:
        return {0:set(),1:set()},{}
    N=n//2
    A,star=build(N)
    for i in range(1,N+1):
        A[N+i]={up(N,f) for f in A[i]}|{low(N,f) for f in A[i]|{ident(i)}}
        for f in A[i]:
            t=len(f)-1
            for g in A[t]:
                star[up(N,f),up(N,g)]=up(N,star[f,g])
                star[low(N,f),g]=up(N,star[f,g])
            for g in A[t]|{ident(t)}:
                star[up(N,f),low(N,g)]=low(N,comp(f,g))
        for g in A[i]:
            star[low(N,ident(i)),g]=up(N,g)
    return A,star

def test(n):
    A,star=build(n)
    def actual(f,g):
        assert g[-1]==len(f)-1
        if f==ident(f[-1]):return g
        if g==ident(g[-1]):return ident(f[-1])
        if len(f)==1 or f[-2]!=f[-1]-1:
            k=f[-2]+1 if len(f)>1 else 0
            return E(actual(E(f,k),g),f[-1])
        if len(g)==1 or g[-2]!=g[-1]-1:
            k=g[-2]+1 if len(g)>1 else 0
            h=E(g,k)
            if h==ident(k):
                return E(ident(f[k]),f[-1])
            return E(actual(f[:k+1],h),f[-1])
        return star[f,g]
    from collections import Counter
    print('height',n,'transports',len(star),'active arrows',sum(map(len,A.values())))
    count=Counter()
    for i in range(n+1):
        for f in A[i]:
            t=len(f)-1
            assert t<=f[crit(f)] and f[-1]==f[-2]+1
            for j in range(t+1):
                h=f[:j+1]
                k=h[-2]+1 if j else 0
                r=E(h,k)
                assert r==ident(k) or r in A[k],(f,j,r)
            for g in A[t]:
                z=star[f,g]
                assert z in A[i]
                assert comp(f,g) in A[i]
                u=len(g)-1
                assert f[u]==len(z)-1
                assert comp(f,g)==comp(z,f[:u+1]),(f,g,z)
                assert z[:-1]==actual(f[:-1],g[:-1]),(f,g,z,actual(f[:-1],g[:-1]))
                for a in A[u]:
                    assert star[comp(f,g),a]==star[f,star[g,a]]
                    count['transport composition identities']+=1
    if n<=16:
        m=n//2
        arrows=[{E(h,i) for j in range(i+1) for h in A[j]|{ident(j)}} for i in range(n+1)]
        for i in range(n+1):
            for f in arrows[i]:
                t=len(f)-1
                for g in arrows[t]:
                    z=actual(f,g)
                    assert z in arrows[i] and comp(f,g) in arrows[i]
                    u=len(g)-1
                    assert len(z)==1+f[u] and comp(f,g)==comp(z,f[:u+1])
                    if i<=m:
                        assert actual(up(m,f),up(m,g))==up(m,z)
                        assert actual(up(m,f),low(m,g))==low(m,comp(f,g))
                        assert actual(low(m,f),g)==up(m,z)
                    count['including stretches']+=1
    print(count)

def tower(N):
    A,star=build(N)
    chain=[base(2)]
    chain[0].Y={}

    def row(f):
        t=len(f)-1
        i=f[-1]
        if t==i:
            return 0
        if f in A[i]:
            return chain[i].Y[f,0]
        k=f[-2]+1 if t else 0
        if k==t:
            z=chain[t+1].J[chain[t].j]
            k+=1
        else:
            z=chain[k].Y[E(f,k),0]
        for j in range(k+1,i+1):
            C=chain[j]
            z=C.I[C.B.K[C.B.r],z]
        return z

    @lru_cache(None)
    def morph(f):
        t=len(f)-1
        i=f[-1]
        C=chain[t]
        D=chain[i]
        if t==i:
            return {x:x for x in C.S}
        if f not in A[i]:
            k=f[-2]+1 if t else 0
            h=morph(E(f,k))
            for j in range(k+1,i+1):
                T=chain[j]
                h={x:T.I[T.B.K[T.B.r],y] for x,y in h.items()}
            return h
        h=morph(f[:-1])
        H={}
        B=C.B
        def record(x,y):
            assert H.setdefault(x,y)==y
        for a in B.S:
            record(C.J[a],D.J[h[a]])
            record(C.X[a],D.X[h[a]])
            for c in B.K:
                record(C.I[c,a],D.I[h[c],h[a]])
        for (v,p),z in C.Y.items():
            record(z,D.Y[star[f,v],h[p]])
        assert len(H)==len(C.S)
        return H

    @lru_cache(None)
    def proj(j,k,x):
        return x if j==k else proj(j-1,k,chain[j].rho[x])

    def extend(i):
        B=chain[-1]
        C=double(B)
        chain.append(C)
        C.Y=Y={(f,p):C.add(1<<crit(f)) for f in sorted(A[i]) for p in B.S if p not in (B.j,B.K[0])}
        G={z:k for k,z in Y.items()}
        for f in A[i]:
            Y[f,B.j]=C.I[B.K[B.r],row(f[:-1])]
            Y[f,B.K[0]]=C.I[0,row(f[:-1])]
        for z,(f,p) in G.items():
            C.rho[z]=B(C.rho[C.J[p]],row(f[:-1]))
        F={}
        for f in A[i]:
            h=morph(f)
            F[f]=[h[proj(i-1,len(f)-1,x)] for x in B.S]
        def upper(p,y):
            if y in G:
                f,a=G[y]
                return Y[f,B.comp(p,a)]
            return C(C.J[p],y)
        def op(x,y):
            if x in G:
                f,p=G[x]
                return upper(p,F[f][C.rho[y]])
            if y in G:
                if x in C.H:
                    return upper(C.H[x],y)
                return C.low[x][C.rho[y]]
            return C(x,y)
        C.build(op)
        for x in C.S:
            for y in C.S:
                assert C.rho[C(x,y)]==B(C.rho[x],C.rho[y])
        all_maps={E(f,i) for k in range(i+1) for f in A[k]|{ident(k)}}
        for f in all_maps:
            H=morph(f)
            T=chain[len(f)-1]
            if f==ident(i):
                continue
            for x in T.S:
                for y in T.S:
                    assert H[T(x,y)]==C(H[x],H[y])
            for x in C.S:
                assert C(row(f),x)==H[proj(i,len(f)-1,x)]
        C.verify()
    for i in range(1,N+1):
        extend(i)
    D=chain[-1]
    gens=[chain[1].X[0]]
    for i in range(2,N+1):
        C=chain[i]
        gens=[C.I[C.B.K[0],x] for x in gens]
        if (i & (i-1))==0:
            gens.append(C.Y[low(i//2,ident(i//2)),0])
    S=set(gens)|{0}
    while True:
        new=S|{D(x,y) for x in S for y in S}
        if len(new)==len(S):
            break
        S=new
    def triple(x):
        return (D.d[x],D.d[D(x,x)],D.d[D(x,D(x,x))])
    T=set(map(triple,S))
    assert all((0,1<<i,1<<j) in T for j in range(1,N+1) for i in range(j))
    assert set(D.d[x] for x in S)==set(range(D.r+2))
    for x in S-{0}:
        b=D.d[D(x,x)]
        if b<D.r:
            assert not D(x,D.K[b+1])
    print('generators',list(map(triple,gens)))
    print('generated labels',len(S),'of',len(D.S))
    print('reduced labels of full table',D.reduced_size())
    return D,gens

# A second, lazy implementation to calculate actual labels through width 257.
# The identity is 0 at every layer. Each nonidentity label is local to its layer.
class Layer:
    def __init__(self,i,levels,A,star):
        self.i=i
        self.top=1<<i
        self.levels=levels
        self.A=A
        self.star=star
        if i:
            self.B=levels[i-1]
            self.j=self.I(self.B.K(self.B.top),self.B.j)
        else:
            self.j=1

    @lru_cache(None)
    def d(self,x):
        if x==0: return self.top+1
        if self.i==0: return int(x==2)
        if x[0]=='J': return self.B.top+self.B.d(x[1])
        if x[0]=='I': return self.B.d(x[2])
        if x[0]=='X': return 0
        return 1<<crit(x[1])

    @lru_cache(None)
    def K(self,v):
        if v>self.top: return 0
        if self.i==0: return (3,2)[v]
        if v<self.B.top: return ('I',0,self.B.K(v))
        return self.J(self.B.K(v-self.B.top))

    def J(self,p):
        return ('J',p) if p else 0

    @lru_cache(None)
    def I(self,c,a):
        if not a: return 0
        B=self.B
        u=B.K(B.top)
        if a==u: return self.J(c)
        b=B.mul(u,a)
        return ('I',0,b) if c==0 or a==b else ('I',c,a)

    def X(self,h):
        if h==self.B.j: return self.j
        if h==self.B.K(0): return self.K(0)
        return ('X',h)

    def Y(self,f,p):
        B=self.B
        if p==B.j: return self.I(B.K(B.top),B.row(f[:-1]))
        if p==B.K(0): return self.I(0,B.row(f[:-1]))
        return ('Y',f,p)

    @lru_cache(None)
    def row(self,f):
        i=self.i
        if i==len(f)-1: return 0
        if f in self.A[i]: return self.Y(f,0)
        if len(f)==i and f[:-1]==tuple(range(i-1)):
            return self.J(self.B.j)
        return self.I(self.B.K(self.B.top),self.B.row(E(f,i-1)))

    @lru_cache(None)
    def rho(self,x):
        if not x: return 0
        B=self.B
        u=B.K(B.top)
        if x[0]=='J': return 0 if B.d(x[1]) else u
        if x[0]=='I': return x[2] if x[1]==B.K(0) else B.mul(u,x[2])
        if x[0]=='X': return B.j if B.d(x[1]) else B.K(0)
        return B.mul(self.rho(self.J(x[2])),B.row(x[1][:-1]))

    def project(self,k,x):
        return x if self.i==k else self.B.project(k,self.rho(x))

    @lru_cache(None)
    def hom(self,f,x):
        t=len(f)-1
        if not x or self.i==t: return x
        if f not in self.A[self.i]:
            return self.I(self.B.K(self.B.top),self.B.hom(E(f,self.i-1),x))
        def h(v):
            return self.B.hom(f[:-1],v)
        if x[0]=='J': return self.J(h(x[1]))
        if x[0]=='I': return self.I(h(x[1]),h(x[2]))
        if x[0]=='X': return self.X(h(x[1]))
        return self.Y(self.star[f,x[1]],h(x[2]))

    @lru_cache(None)
    def compose(self,a,b):
        while a and b:
            a,b=self.mul(a,b),a
        return a or b

    @lru_cache(None)
    def mul(self,x,y):
        if not x or not y: return y
        if self.i==0: return ((0,2,0,2),(0,3,0,3),(0,0,0,0))[x-1][y]
        B=self.B
        if x[0]=='J':
            p=x[1]
            if y[0]=='J': return self.J(B.mul(p,y[1]))
            if y[0]=='I': return self.I(B.mul(p,y[1]),y[2])
            if y[0]=='X': return self.X(B.compose(p,y[1]))
            return self.Y(y[1],B.compose(p,y[2]))
        if x[0]=='I': return self.I(x[1],B.mul(x[2],self.rho(y)))
        if x[0]=='X': return self.J(B.mul(x[1],self.rho(y)))
        return self.mul(self.J(x[2]),self.hom(x[1],self.project(len(x[1])-1,y)))

def lazy(n):
    A,star=build(n)
    levels=[]
    gens=[]
    for i in range(n+1):
        C=Layer(i,levels,A,star)
        levels.append(C)
        if i==0: continue
        gens=[C.I(C.B.K(0),x) for x in gens]
        if i==1: gens.append(C.X(0))
        elif not (i & (i-1)): gens.append(C.Y(low(i//2,ident(i//2)),0))
    def triple(x):
        return C.d(x),C.d(C.mul(x,x)),C.d(C.mul(x,C.mul(x,x)))
    rows=[gens[0]]
    for j,x in enumerate(gens[1:]):
        q=1<<(1<<j)
        assert triple(x)==(1,q,q*q)
        rows=rows+[C.mul(x,w) for w in rows]
    assert [triple(x) for x in rows]==[(0,1<<k,2<<k) for k in range(n)]
    sample=set(rows+gens+[0])
    sample.update(C.mul(x,y) for x in gens for y in gens)
    for x in sample:
        for y in sample:
            assert (not C.mul(x,C.mul(x,C.mul(x,y))))==(C.d(x)<=C.d(y))
            for z in sample:
                assert C.mul(x,C.mul(y,z))==C.mul(C.mul(x,y),C.mul(x,z))
    print('lazy width',C.top+1,'generators',list(map(triple,gens)),
          'sample LD triples',len(sample)**3)

if __name__=='__main__':
    for n in (2,4,8,16,32,64):
        test(n)
    for n in (4,8,16,32):
        lazy(n)
    if '--full' in sys.argv:
        tower(4)
