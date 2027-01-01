# Provenance. Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/Vopenka-checks.py in the project's private working repository.
# Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Reproduce the finite examples in Greedy words and Vopěnka cardinals.
Run with Python 3 without -O. Uses only the standard library.
"""
if not __debug__:
    raise RuntimeError('Checks require assertions. Omit -O.')
from itertools import product

# Two intervals. Each row is an increasing partial function.
B=range(40)
X=[{z+t for z in (0,20) for t in range(b+1)} for b in [1,2,6,19]]
R={x:{} for x in B}
jumps={}
for z in (0,20):
    for i,j,c,m,start,u in [(0,1,1,2,3,5),(0,2,1,6,7,18),(1,2,2,6,13,19)]:
        f={x:x if x<z+c else x+(start-c) for x in X[2] if x<=z+m}
        R[z+u]=f
        jumps[z,i,j]=z+u
        if j==2:
            R[f[z+5]]={f[x]:f[y] for x,y in R[z+5].items()}
for u,F in R.items():
    assert all(max(x,y)<u for x,y in F.items())
    assert all(F[x]<F[y] for x,y in product(F,repeat=2) if x<y)
    for x,y,z in product(F,repeat=3):
        assert (R[x].get(y)==z)==(R[F[x]].get(F[y])==F[z])
def word(x,y):return x,y,R[x].get(y)
D=[word(x,y) for x,y in product(B,repeat=2)]
K=[];r={}
for w in D:
    a=next((v for v in K if w[0]==v[1] and w[1]==v[0] and w[2]==v[0]),None)
    if a is None:K.append(w);a=w
    r[w[:2]]=a[:2]
assert all((r[x,y]==(x,y))==(R[x].get(y)!=y) for x,y in product(B,repeat=2))
for i in range(3):
    for x,y in product(X[i],repeat=2):
        assert set(r[x,y])<=X[i+1]
        if y in R[x]: assert R[x][y] in X[i+1]
for (z,i,j),u in jumps.items():
    F=R[u]
    c=z+[1,2,6][i];t=z+[1,2,6][j]
    assert u in X[j+1] and F[c]>t and F[t]<z+20
    S={x for x in X[2] if x<=t}
    assert S<=F.keys() and set(F.values())<=X[3]
    assert all(F[x]==x for x in S if x<c)
    if i:S|=X[i-1]
    for v in product(S,repeat=2):
        w=tuple(F[x] if x<=t else x for x in v)
        assert (r[v]==v)==(r[w]==w)
print('checked',len(jumps),'jumps,',len(D),'words,',len(K),'kept')
print({u:F for u,F in R.items() if F})
from itertools import product
def check():
    F={(2,3),(5,6,7,8,9),(0,5,6,11,12),(0,1,5,6,7),(0,1,2,5,6)}
    dom=lambda f:len(f)-1
    crit=lambda f:next(i for i,y in enumerate(f) if i!=y)
    def app(f,g):
        assert g[-1]<dom(f)
        given={f[i]:f[y] for i,y in enumerate(g)}
        L=[]
        for i in range(f[dom(g)]+1):
            L.append(given.get(i,L[-1]+1 if L else 0))
        return tuple(L)
    while True:
        G=F|{app(f,g) for f,g in product(F,repeat=2) if g[-1]<dom(f)}
        if G==F:break
        F=G
    print(len(F))
    for f in F:
        assert all(x<y for x,y in zip(f,f[1:])) and dom(f)<f[crit(f)] and f[-1]<=13
        H=set()
        for g in F:
            if g[-1]>=dom(f):continue
            h=app(f,g)
            assert h not in H
            H.add(h)
            assert (crit(h),dom(h),h[-1])==(f[crit(g)],f[dom(g)],f[g[-1]])
            assert all(h[f[x]]==f[y] for x,y in enumerate(g))
            if g[-1]<crit(f):assert h==g
            for r in F:
                if r[-1]<dom(g):assert app(f,app(g,r))==app(h,app(f,r))
    for b,d in [(0,1),(1,4),(4,13)]:
        for a in range(b):assert any(crit(f)==a and dom(f)==b and f[-1]<d for f in F)
    print('typed OK')
check()

def separated_example(n,marks,rows):
    from itertools import combinations
    m=2**n
    T=[list(range(m))]+[[0]*m for _ in range(1,m)]
    for x in reversed(range(1,m)):
        T[x][1]=(x+1)%m
        for y in range(2,m):
            T[x][y]=T[T[x][y-1]][T[x][1]]
    def level(x):
        return (x&-x).bit_length()-1 if x else n
    S=set(rows)|{0}
    while True:
        new={T[x][y] for x in S for y in S}
        if new<=S:break
        S.update(new)
    for x,y,z in product(S,repeat=3):
        assert T[x][T[y][z]]==T[T[x][y]][T[x][z]]
    for x,y in product(S,repeat=2):
        assert (T[x][T[x][y]]==0)==(level(x)<=level(y))
    for s in range(1,len(marks)//2+1):
        for pts in combinations(marks,2*s):
            assert any(level(x)==pts[0] and all(level(T[x][y])==pts[s+h]
                       for h in range(s) for y in S if level(y)==pts[h]) for x in S)
    assert set(marks)<={level(x) for x in S}
    print('Separated tuple example mod',m,'checked on',len(S),'labels')
separated_example(4,[0,1,2,3],[13,11,7,10,6,4,3])
separated_example(9,[0,1,2,4,8],[509,507,495,255,506,494,254,492,252,240,491,251,239,207,14])
