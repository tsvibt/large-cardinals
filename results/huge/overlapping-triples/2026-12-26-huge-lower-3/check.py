# Provenance. Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-3/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Check the binary slots and the lifted witnesses for four and five marks.
Python 3.9+, no dependencies, assertions enabled.
The five-mark construction and period reduction follow huge-elementary-2.
"""
from itertools import combinations

def example(h):
    size = 1 << h
    rows = [list(range(size))] + [None]*(size-1)
    for a in range(size-1, 0, -1):
        r = [0]
        x = (a+1) % size
        while x:
            r.append(x)
            x = rows[x][(a+1) % len(rows[x])]
        rows[a] = r

    c,b = size-7,size-30
    if h==17:
        rows[12] = [rows[12][i%16] % 65536 + (i//16)*65536 for i in range(32)]
    def op(x,y):
        return rows[x][y%len(rows[x])]
    def lev(x):
        return (x & -x).bit_length()-1 if x else h
    def act(x,i):
        return lev(op(x,1<<i))
    A = {c,b,0} | ({12} if h==17 else set())
    while True:
        old = A.copy()
        reps = {len(rows[x]):set() for x in old}
        for r in reps:
            reps[r] = sorted({x%r for x in old})
        A.update(op(x,i) for x in old for i in reps[len(rows[x])])
        if old==A:
            break
    assert len(A)==(28 if h==5 else 2932)
    label = {lev(x):x for x in sorted(A)}
    assert len(label)==h+1
    def clip(t,x):
        for _ in range(3):
            x = op(label[t],x)
        return x
    n = (h-1).bit_length()-1
    B = {1:b}
    if n==4:
        Q=op(12,b)
        B.update({2:Q,3:op(op(Q,b),Q)})
    U,W = {},{}
    for i in range(1,n):
        x = 1 << i
        assert (lev(B[i]),act(B[i],1),act(B[i],2))==(1,x,2*x)
        U[i]=clip(2*x,B[i])
        W[i]=op(U[i],c)
        assert all(act(W[i],j)==x+j for j in range(x))
        assert act(W[i],x)==h
    def F(S,y):
        for i in sorted(S):
            y=op(W[i],y)
        return y
    pairs=[]
    for k in range(n):
        for S in combinations(range(1,n),k):
            pairs.extend(lev(F(S,label[i])) for i in [0,1])
    assert sorted(pairs)==list(range(h-1))
    a,d = clip(h-1,label[h-2]),0
    word = [F(range(2,n),b)]
    for i in range(1,n):
        S = range(i+1,n)
        u = F(S,U[i])
        a,d = op(a,u),op(d,u)
        word[:(0 if i==1 else 1)]=[F(S,c)]*(1 if i==1 else 2)
    # Refine by every argument, grouping columns by row period.
    part = {x:lev(x) for x in A}
    groups = {x:len(rows[x]) for x in A}
    for step in range(n):
        assert part[a]==part[d]
        keys={}
        new={}
        for x in sorted(A):
            # At step zero give the actual full mask.
            key = (part[x],tuple(act(x,i) for i in range(h)) if step==0 else
                   tuple(part[op(x,y)] for y in reps[groups[x]]))
            new[x]=keys.setdefault(key,len(keys))
        # Mask length equals the period exponent in these examples.
        if step==0:
            assert all(sum(act(x,i)<h for i in range(h))==groups[x].bit_length()-1
                       for x in A)
        part=new
    assert part[a]!=part[d]
    print("depth",n,"pair",a,d,"probe word",word)
    for x in word:
        a,d=op(a,x),op(d,x)
    assert lev(a)!=lev(d)
    print("final levels",lev(a),lev(d))

if __name__=='__main__':
    example(5)
    example(17)
