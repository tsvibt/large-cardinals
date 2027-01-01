# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-5/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Run python3 check.py. Pure Python, no Laver table library."""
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
                g,fg=M[y],M[f[y]]
                assert all(f[g[z]]==fg[f[z]] for z in S)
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
    C.verify()
    return C

def lift(C,D,h):
    B=C.B
    F={}
    def record(x,y):
        assert F.setdefault(x,y)==y
    for a in B.S:
        record(C.J[a],D.J[h[a]])
        record(C.X[a],D.X[h[a]])
        for t in B.K:
            record(C.I[t,a],D.I[h[t],h[a]])
    for x in C.S:
        assert D.rho[F[x]]==h[C.rho[x]]
        for y in C.S:
            assert F[C(x,y)]==D(F[x],F[y])
    return F

def internalize(D,F,b):
    C=D.B
    r=C.d[b]
    for x in C.S:
        assert D.rho[F[x]]==C(b,x)
    Y={p:D.add(r) for p in C.S}
    G={z:p for p,z in Y.items()}
    for z,p in G.items():
        D.rho[z]=C(D.rho[D.J[p]],b)
    def op(x,y):
        if x in G:
            return D(D.J[G[x]],F[D.rho[y]])
        if y in G:
            if x in D.H:
                return Y[C.comp(D.H[x],G[y])]
            return D.low[x][D.rho[y]]
        return D(x,y)
    D.build(op)
    D.verify()
    return Y[0]

def overlap(B,m):
    assert m>0
    r=B.r
    q=r*2**m
    chain=[B]
    h={x:x for x in B.S}
    for i in range(1,m+1):
        C=double(chain[-1])
        chain.append(C)
        h={x:C.I[C.B.K[C.B.r],y] for x,y in h.items()}
        b=C.J[B.j] if i==1 else C.I[C.B.K[C.B.r],b]
    for t in range(1,m+1):
        D=double(chain[-1])
        chain.append(D)
        h=lift(chain[t],D,h)
        F={}
        for x in D.B.S:
            v=x
            for step in range(m+t-1,t,-1):
                v=chain[step].rho[v]
            F[x]=h[v]
        b=internalize(D,F,b)
    assert (r,q,q*2**m) in D.triples()
    assert all((0,r*2**i,r*2**j) in D.triples()
               for j in range(1,2*m+1) for i in range(j))
    print('reduced labels',D.reduced_size(),'new crossing',(r,q,q*2**m))
    return D

if __name__=='__main__':
    import sys
    D=overlap(base(2),1)
    overlap(base(3),1)
    if '--long' in sys.argv:
        overlap(D,1)
        overlap(base(2),2)
