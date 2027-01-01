# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd-selection.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Checks for dd-selection.md. Python 3.9+, no dependencies. Run with assertions."""
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def compose(a,b):
    return tuple(a[i] for i in b if i<len(a))

def cut(a,n):
    return tuple(x for x in a if x<n)

def d(a):
    return next((i for i,x in enumerate(a) if i!=x),len(a))

def sig(a,b,s):
    return (compose(a,b),a[d(b)] if d(b)<len(a) else s)

def v(i):
    return (i & -i).bit_length()-1

class Table:
    """Indices 1 through N. The tag N denotes zero."""
    def __init__(self,n):
        N=self.N=2**n
        rows=self.rows=[None]*(N+1)
        rows[N]=list(range(1,N+1))
        for i in range(N-1,0,-1):
            row=[i+1]
            while row[-1]!=N:
                assert row[-1]>i and len(row)<N
                w=rows[row[-1]]
                row.append(w[i%len(w)])
            assert N%len(row)==0
            rows[i]=row
        self.ids=range(1,N+1)
        self.J=[None]+[tuple(v(self.star(i,1<<j)) for j in range(n)
                              if self.star(i,1<<j)!=N) for i in self.ids]
        for i in self.ids:
            a=self.J[i]
            assert tuple(sorted(set(a)))==a and d(a)==v(i)
            assert all(v(self.star(i,1<<j))==(a+(n,)*(n+1))[j] for j in range(n+1))
        for i,j in product(self.ids,repeat=2):
            a,b=self.J[i],self.J[j]
            c=self.J[self.star(i,j)]
            assert (compose(c,a),d(c))==sig(a,b,n)
            assert compose(a,b)==self.J[self.dot(i,j)]
    def star(self,i,j):
        row=self.rows[i]
        return row[(j-1)%len(row)]
    def dot(self,i,j):
        return (self.star(i,j+1)-2)%self.N+1

small=Table(5)
big=Table(9)
F=set(small.J[1:])

# Symbols for 0,p,q,t,R,end are 0,10,...,50. Intermediate symbols
# are names for formal values, not distances or ordinal arithmetic.
def functions(case):
    x,i,j=case
    A={0:10,10:20,20:40}
    B={10:20,20:40}
    C={0:20,10:30,20:40}
    D={20:30,30:40}
    if x==1:
        A.update({1:11,11:21})
        B[11]=21
        C.update({1:21,11:31})
        D[21]=31
    if x==11:
        A[11]=i
        B[11]=j
        C[11]=31
        D[21]=34
        D[22]=35
    if x==21:
        D[21]=31
    def action(mapping,lo,hi):
        def f(u):
            if u<lo:return u
            if u>hi:return 50
            return mapping[u]
        return f
    return [None,action(A,0,20),action(B,10,20),action(C,0,20),
            action(D,20,30),action({30:40},30,30),action({40:50},40,40)]

def five():
    cases=[(x,0,0) for x in (0,1,10,20,21,30,31,40,50)]
    cases.extend((11,i,j) for i in (21,30,32) for j in (22,30,33))
    # Entry 0 is a temporary identity to make the recursive lists uniform.
    W=[(),(1,),(2,),(3,),(4,)]
    W+=[(4,)+w for w in W[1:4]]
    W+=[(5,)+w for w in W]
    W+=[(6,)+w for w in W]
    W+=[()]
    assert len(W)==33
    @lru_cache(None)
    def values(word):
        result=[]
        for case in cases:
            x=case[0]
            f=functions(case)
            for i in reversed(word):
                x=f[i](x)
            result.append(x)
        return tuple(result)
    for i in small.ids:
        expected=tuple(10*j for j in small.J[i])+(50,)*(6-len(small.J[i]))
        assert tuple(values(W[i])[k] for k in (0,2,3,5,7,8))==expected
        assert min(([None,0,1,0,2,3,4][k] for k in W[i]),default=5)==v(i)
    for i,j in product(small.ids,repeat=2):
        a,b=W[i],W[j]
        assert values(a+b)==values(W[small.star(i,j)]+a)
        assert values(a+b)==values(W[small.dot(i,j)])
    print("A5: all 1024 pairs, both laws, all 18 symbolic cases")

def nine():
    assert big.J[1]==(1,2,4,8)
    assert {cut(big.J[i],5) for i in big.ids}==F
    assert all(compose(a,b) in F for a,b in product(F,repeat=2))
    for i in big.ids:
        a=big.J[i]
        if i%16:
            assert len(a)<=5
            if len(a)==5:assert a==(4,5,6,7,8)
        else:
            assert a==tuple(range(4))+tuple(4+x for x in small.J[i//16])
    for i,j in product(big.ids,repeat=2):
        k=big.dot(i,j)
        if i%16 or j%16:
            assert k%16
        else:
            assert k==16*small.dot(i//16,j//16)
            assert big.star(i,j)==16*small.star(i//16,j//16)
    print("A9: all 262144 pairs, projection, products and upper block")

def forbidden(c):
    return ((len(c)>=3 and c[0]==2 and c[1]>=4) or
            (len(c)>=5 and c[:2]==(0,1) and c[2]>=4))

# The order-type check for the length lemma, adapted from check-dd-trimming.py.
def shape(a,s):
    if d(a)>=4:return True
    if cut(a,5) not in F:return False
    if len(a)<=2:return True
    if a[0]>=4:
        return len(a)<=4 or (len(a)==5 and a[0]==4 and a[-1]==s-1)
    if len(a)==3:
        return a[:2] in ((0,1),(0,2),(1,2),(2,3)) or a==(0,4,s-1)
    if len(a)==4:
        return a[:3] in ((0,1,2),(0,1,3)) or a==(1,2,4,s-1)
    return False

def finite_shapes():
    s=12
    M=[c for k in range(6) for c in combinations(range(s),k)]
    for a in M:
        if d(a)>=4 or (a and a[0]>=4) or not shape(a,s):continue
        keys={sig(a,b,s) for b in F}
        for c in M:
            if shape(c,s) or forbidden(c):continue
            y=compose(c,a)
            if len(c)!=max(d(c),a[len(y)-1]+1 if y else 0):continue
            assert (y,d(c)) not in keys,(a,c)
    print("Trimmed shape induction: order types verified")

def generators(T):
    # All unassigned tags are generated by words in the selected tags.
    G=[]
    words={T.N:()}
    for i in range(1,T.N):
        if i in words:continue
        G.append(i)
        todo=[(i,x) for x in words]
        while todo:
            a,x=todo.pop()
            c=T.dot(a,x)
            if c in words:continue
            words[c]=(a,)+words[x]
            todo.extend((b,c) for b in G)
    assert len(words)==T.N
    print("Generators for",T.N,"tags:",G)

if __name__=="__main__":
    five()
    nine()
    finite_shapes()
    generators(small)
    generators(big)

def concrete_13():
    s=13
    h=(1,2,4,12)
    z=(4,6,8,10,12)
    def answer(a,b):
        if a==(0,4,12) and b[:2]==(1,2):return z
        y,p=sig(a,b,s)
        c=list(range(p))
        for i,x in zip(a,y):
            if i<p:continue
            while len(c)<i:c.append(max(p+1,c[-1]+1 if c else 0))
            c.append(x)
        return tuple(c)
    def verify(B):
        assert all(tuple(sorted(set(a)))==a and all(0<=i<s for i in a) for a in B)
        for a in B:
            offers={(compose(c,a),d(c)) for c in B}
            assert all(sig(a,b,s) in offers for b in B)
    old={h}
    while True:
        C={answer(a,b) for a,b in product(old,repeat=2)}-old
        if not C:break
        old.update(C)
    verify(old)
    for a,b in product(old,repeat=2):
        c=answer(a,b)
        assert (compose(c,a),d(c))==sig(a,b,s)
        y=compose(a,b)
        assert d(c)==s or len(c)==max(d(c),a[len(y)-1]+1 if y else 0)
    assert z in old
    B0=old|{tuple(range(i)) for i in range(s+1)}
    while True:
        C={compose(a,b)for a,b in product(B0,repeat=2)}-B0
        if not C:break
        B0.update(C)
    verify(B0)
    a=answer(z,h)
    b=answer(a,a)
    c=answer(b,a)
    e=answer(c,a)
    f=answer(e,e)
    W=[tuple(range(s)),a,b,c,e]
    W.extend([compose(e,x) for x in W[1:4]])
    W.extend([compose(f,x) for x in W])
    W.extend([cut(x,12) for x in W])
    W.append(tuple(range(s)))
    assert set(W)<=B0
    P=(0,1,2,3,4,z[1],z[2],c[z[1]],12)
    chosen=[None]+[W[i//16] if i%16==0 else compose(P,big.J[i]) for i in big.ids]
    assert chosen[1]==h and chosen[-1]==tuple(range(s))
    for i,j in product(big.ids,repeat=2):
        a,b,c=chosen[i],chosen[j],chosen[big.star(i,j)]
        assert compose(a,b)==chosen[big.dot(i,j)]
        assert (compose(c,a),d(c))==sig(a,b,s)
    extension=B0|{compose(f,chosen[i]) for f in B0 if d(f)>=4 for i in big.ids if i%16}
    assert old<=extension and set(chosen[1:])<=extension
    verify(extension)
    print("Width 13:",len(old),"original,",len(B0),"after cuts and composition,",
          len(extension),"final,",len(extension)**2,"board pairs,",len(set(chosen[1:])),"selected masks")

if __name__=="__main__":
    concrete_13()
