# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-dd-returns.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Python 3.10+, standard library. Check the finite calculations in dd-returns.md.
Run with --extend to include the two one-position searches through width 21.
"""
from collections import defaultdict
from itertools import product
import sys

def d(a):
    return next((i for i,x in enumerate(a) if i!=x),len(a))

def comp(a,b):
    return tuple(a[i] for i in b if i<len(a))

H=(1,2,4,8)
X=(8,9,10,12,14,15)
A=(0,8)

def response(a,b,exception):
    if exception and (a,b)==(A,(1,)):
        return X
    targets=comp(a,b)
    p=next((i for i in a if i not in targets),16)
    c=list(range(p))
    for x,y in zip(a,targets):
        if x<p:
            continue
        start=max(p+1,c[-1]+1 if c else 0)
        c.extend(range(start,start+x-len(c)))
        c.append(y)
    return tuple(c)

def generate(exception):
    B={H}
    seen=set()
    while True:
        new=set()
        for a,b in product(B,repeat=2):
            if a in seen and b in seen:
                continue
            c=response(a,b,exception)
            assert tuple(sorted(set(c)))==c and all(0<=j<16 for j in c)
            assert comp(c,a)==comp(a,b) and d(c)==(a[d(b)] if d(b)<len(a) else 16)
            new.add(c)
        if new<=B:
            return B
        seen=B
        B=B|new

def offers(B,a):
    M=defaultdict(set)
    for c in B:
        M[d(c),comp(c,a)].add(c)
    return M

def verify(B,n):
    for a in B:
        assert all(a[:j] in B for j in range(len(a)))
        M=offers(B,a)
        for b in B:
            p=a[d(b)] if d(b)<len(a) else n
            assert M[p,comp(a,b)]

def rank_rounds(B,n):
    full=tuple(range(n))
    # One requirement per distinct answer set. Activate a when all its
    # requirements have a witness from strictly earlier rounds.
    waiting=defaultdict(list)
    left={}
    for a in B-{full}:
        M=offers(B,a)
        keys={(a[d(b)],comp(a,b)) for b in B if d(b)<len(a)}
        left[a]=len(keys)
        for k in keys:
            flag=[False]
            for c in M[k]:
                waiting[c].append((a,flag))
    seen={full}
    batch={full}
    rounds=0
    while batch:
        nxt=set()
        for c in batch:
            for a,flag in waiting[c]:
                if not flag[0]:
                    flag[0]=True
                    left[a]-=1
        for a in left:
            if not left[a] and a not in seen:
                nxt.add(a)
        if nxt:
            rounds+=1
        seen.update(nxt)
        batch=nxt
    assert seen==B
    return rounds

def step(B,n):
    Xs=[set() for _ in range(n)]
    Y=defaultdict(list)
    for b in B:
        for j,r in enumerate(b):
            if j<r:
                Xs[r].add(b[:j])
        Y[d(b),len(b)].append(b)
    R={}
    for a in B:
        R[a]=[]
        if len(a)==n:
            continue
        for b in Xs[len(a)]:
            v=comp(a,b)
            q=[c for c in Y[a[d(b)],a[len(b)]] if comp(c,a)==v]
            R[a].append(q)
            if not q:
                break
    E=set(B)
    while True:
        F={a for a in E if all(any(c in E for c in q) for q in R[a])}
        if F==E:
            break
        E=F
    return B|{a+(n,) for a in E}

def main():
    B=generate(True)
    core=generate(False)
    assert len(B)==469 and X in B
    assert {d(a) for a in B}==set(range(17))
    assert {a for a in B if not a or a[-1]<9}|{tuple(range(16))}==core|{tuple(range(9))}
    print("Board and trimmed closure at width 16",len(B),len(core))
    verify(B,16)
    verify({tuple(x for x in a if x<9) for a in core},9)
    p=lambda i:tuple(range(i))
    def check(a,b,c):
        assert {a,b,c}<=B
        M=offers(B,a)
        assert M[a[d(b)],comp(a,b)]=={c}
    assert response(A,(1,),True)==X
    check(X,p(5),p(15))
    check(p(15),A,A)
    a=(0,2,4)
    c=(2,3,4)
    check(H,H,a)
    check(a,H,c)
    check(c,a,(0,1,2,4))
    check((0,1,2,4),a,(0,2))
    assert not any(b[2:4]==(4,5) for b in B)
    print("Both return calculations verified")
    rounds=rank_rounds(B,16)
    assert rounds==452
    print("Strict rank rounds after identity",rounds)
    if '--extend' in sys.argv:
        D={()}
        for n in range(21):
            D=step(D,n)
            if n>=16:
                B=step(B,n)
            if n>=15:
                print(n+1,len(B),len(D),len(B-D),flush=True)
                assert not any(a[:4]==H and len(a)>4 for a in B|D)
        assert (len(B),len(D),len(B-D))==(1988,2982,390)
        verify(B,21)
        verify(D,21)
        print("Both width-21 boards independently checked for all pairs")
if __name__=="__main__":
    main()
