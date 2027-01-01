# Provenance. Imported 2026-12-31. Source: branch cardinals/strong-restrictions, commit 1c4ad240ab34, path jobs/2026-12-26-strong-cardinals/check-cell-ranks.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small finite checks of the two rank arguments. Python 3.10+, assertions on.
No ordinal library. An Omega term is a tuple of pairs (A,B) denoting
a sum of Omega^A sigma(B), with strictly decreasing A. Empty is zero.
"""
from functools import cache, cmp_to_key
from itertools import product
from random import Random
from fractions import Fraction
import sys

sys.setrecursionlimit(8000)
Z = ()
def sign(x):
    return (x>0)-(x<0)

@cache
def support(a):
    return frozenset(b for x,b in a).union(*(support(x) for x,b in a))

@cache
def cmp(a,b):
    if a==b: return 0
    for (x,c),(y,d) in zip(a,b):
        v = cmp(x,y) or small(c,d)
        if v: return v
    return sign(len(a)-len(b))

@cache
def small(a,b):
    """Compare sigma(a) with sigma(b)."""
    if a==b: return 0
    if cmp(a,b)>0: return -small(b,a)
    return -1 if all(small(x,b)<0 for x in support(a)) else 1

def sig(a):
    return ((Z,a),)

def plus(a,k=1):
    for _ in range(k):
        if a and not a[-1][0]:
            a = a[:-1]+((Z,sig(a[-1][1])),)
        else:
            a = a+((Z,Z),)
    return a

def power(a):
    return ((a,Z),)

ONE = sig(Z)
OM = power(ONE)
def catalog():
    bysize=[[],[Z]]
    for size in range(2,12):
        bucket=[]
        for i in range(1,size-1):
            for j in range(1,size-i):
                for a,b,tail in product(bysize[i],bysize[j],bysize[size-i-j]):
                    if not tail or cmp(a,tail[0][0])>0:
                        bucket.append(((a,b),)+tail)
        bysize.append(bucket)
    terms=sorted([a for row in bysize for a in row],key=cmp_to_key(cmp))
    # Vary the supports and include some terms beyond the small size cutoff.
    rng=Random(771)
    for _ in range(36):
        a,b=rng.choice(terms),rng.choice(terms)
        terms.append(((a,b),))
    return sorted(set(terms),key=cmp_to_key(cmp))

def greedy_check(terms):
    todo=set(terms)
    for a in terms:
        assert support(a)<=todo
    out=[]
    while todo:
        a=next(x for x in terms if x in todo and support(x).isdisjoint(todo))
        out.append(a)
        todo.remove(a)
    assert all(small(x,y)<0 for i,x in enumerate(out) for y in out[i+1:])
    assert all(cmp(x,y)<0 for i,x in enumerate(terms) for y in terms[i+1:])
    print('Full and collapsed comparisons, including independent ready-list order:',len(out),'terms')
    return out

# A local letter is a decreasing word of triples. A second argument is
# (0,index) for an earlier start or (1,word) for another local letter.
def local(w):
    return (1,w)
def diag(w,i=1):
    return ((w,local(w),i),)

@cache
def form(a,order):
    return tuple((form(x,order),(0,order.index(b)),1) for x,b in a)

def iterate(a,n):
    return diag(a)*n

def insertion_test(terms,order):
    assert all(form(x,order)<form(y,order) for x,y in zip(terms,terms[1:]))
    rng=Random(413)
    count=nested=0
    for _ in range(50):
        todo=set(terms)
        live=[]
        while todo:
            a=rng.choice([a for a in terms if a in todo and support(a).isdisjoint(todo)])
            i=order.index(a)
            pos=next((j for j,k in enumerate(live) if i<k),len(live))
            if pos<len(live):
                b=order[live[pos]]
                assert all(order.index(c)<i for c in support(b))
                assert form(a,order)<form(b,order)
                assert diag(form(a,order))<diag(form(b,order))
                nested+=1
            assert all(order.index(c) in live[:pos] for c in support(a))
            live.insert(pos,i)
            todo.remove(a)
            count+=1
    words=[form(a,order) for a in terms]
    for w,v in zip(words,words[1:]):
        assert w<diag(w)
        assert iterate(w,1)<iterate(w,7)<iterate(v,1)
    print('Dependency-first insertions:',count,'of which under stored caps:',nested)

def rank_test():
    # Sample decorated components. External references here are component starts.
    # Components have permanent names, independent of their rank intervals.
    root=Fraction(1)
    L,U,T,cap={},{},{},{root:None}
    starts={}
    @cache
    def W(w):
        exps=[]
        for a,(local_flag,b),i in w:
            first=plus(W(a),2)
            second=(W(b) if b else OM) if local_flag else starts[b]
            assert cmp(second,power(first))<0
            arg=power(first)+second
            exp=plus(power(plus(arg)),i)
            if exps: assert cmp(exps[-1],exp)>=0
            exps.append(exp)
        from itertools import groupby
        return tuple((a,plus(Z,len(list(run))-1)) for a,run in groupby(exps))
    def rank(c,w):
        if c==root: return power(plus(W(w)))
        code=plus(T[c]+W(w))
        assert cmp(W(w),T[c])<0
        r=sig(code)
        assert cmp(L[c],r)<0 and cmp(r,U[c])<0
        return r
    def add(c,a):
        assert cap[c] is None or a<cap[c]
        left=max((x for x in cap if x<c),default=None)
        z=(left+c)/2 if left is not None else c-1
        rho=ONE if left is None else U[left]
        R=plus(W(diag(a,2)))
        T[z]=((R,rho[0][1]),)
        L[z]=sig(T[z])
        U[z]=sig(((R,rho),))
        assert cmp(rho,L[z])<0 and cmp(L[z],U[z])<0
        if c!=root: assert cmp(U[z],L[c])<0
        cap[z]=a
        starts[z]=rank(z,Z)
        return z
    def words(c):
        labels=[(0,t) for t in cap if t<c]+[local(Z)]
        firsts=[Z,diag(Z),diag(diag(Z))]
        keys=[(s,b,i) for s,b,i in product(firsts,labels,range(3)) if b<=local(s)]
        out=[Z]+[(k,) for k in keys]+[(k,k) for k in keys]
        return sorted(w for w in out if cap[c] is None or w<diag(cap[c],1))
    parent=add(root,diag(diag(diag(Z))))
    add(parent,diag(diag(Z)))
    add(root,diag(diag(Z)))
    # Each birth below an old cap can use mixed coordinates just made available.
    for _ in range(4):
        b=max(x for x in cap if x<parent)
        add(parent,((diag(Z),(0,b),2),))
    count=0
    old=None
    for c in sorted(cap):
        for w in words(c):
            r=rank(c,w)
            if old is not None: assert cmp(old,r)<0
            old=r
            count+=1
    print('Checked increasing decorated ranks:',count,'letters in',len(cap),'components')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled.')
    terms=catalog()
    order=tuple(greedy_check(terms))
    insertion_test(terms,order)
    rank_test()
