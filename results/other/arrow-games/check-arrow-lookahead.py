# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-arrow-feedback.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: file renamed.
# Not peer reviewed.
"""Finite checks for arrow games with partial information. Python 3.10+, no packages."""
from itertools import product
from functools import cache

# An ordinal below epsilon_0 is a tuple of its exponents, non-increasing,
# with repetitions. Python tuple order on these terms is ordinal order.
z = ()
def plus_power(a,b):
    return tuple(e for e in a if e>=b)+(b,)

def step(a,b):                 # fundamental step with b copies
    assert a and b>=1
    if not a[-1]: return a[:-1]
    if not a[-1][-1]: return a[:-1]+(a[-1][:-1],)*b
    return a[:-1]+(step(a[-1],b),)

def hereditary(m,b):
    out=[]
    i=0
    while m:
        m,d=divmod(m,b)
        if d: out.extend([hereditary(i,b)]*d)
        i+=1
    return tuple(reversed(out))

def value(a,b,cap):
    # Saturate instead of computing a tower of integers.
    total=0
    for e in a:
        k=value(e,b,cap)
        if k>=cap.bit_length(): return cap
        total+=b**k
        if total>=cap: return cap
    return total

def height(a):
    return 0 if not a else 1+height(a[0])

def all_terms(depth,b):
    # All terms of bounded depth with all coefficients < b.
    terms=[z]
    for _ in range(depth):
        terms=[sum(((e,)*d for e,d in zip(reversed(terms),ds)),())
               for ds in product(range(b),repeat=len(terms))]
    return sorted(terms)

def check_step():
    from bisect import bisect_left
    for h,b in [(3,2),(2,3),(2,4),(1,8)]:
        ts=all_terms(h,b)
        for a in ts[1:]:
            x=step(a,b)
            assert x<a and x>=ts[bisect_left(ts,a)-1]
        for m,a in enumerate(ts):
            assert a==hereditary(m,b)
    for m in range(1,301):
        a=hereditary(m,2)
        g=a
        for i in range(12):
            if not g: break
            b=i+3
            q=value(g,b,10**8)
            if q>=10**8: break
            g=hereditary(q-1,b)
            a=step(a,b)
            assert a>=g

# Deferred insertions in the lower bound. A token has a permanent integer ID.
# Execute with the requested (possibly non-maximal) arrow and, independently,
# with the canonical maximal arrow. Both must give a legal run.
class Line:
    def __init__(self):
        self.order=[]
        self.arrow={}
        self.greedy={}
        self.rank={}
        self.log=[]
    def put(self,y,p):
        # p = None is only used at the origin. y = None appends during setup.
        u=len(self.order)
        i=self.order.index(y) if y is not None else u
        if not u:
            assert p is None
            self.rank[u]=z
        else:
            j=self.order.index(p)
            assert j<i
            if y is not None:
                assert j<self.order.index(self.arrow[y])
                k=self.order.index(self.greedy[y])-1
            else:
                k=i-1
            assert j<=k<i
            self.greedy[u]=self.order[k]
            self.arrow[u]=p
            r=plus_power(self.rank[self.order[i-1]], self.rank[p])
            assert self.rank[self.order[i-1]]<r
            if y is not None: assert r<self.rank[y]
            self.rank[u]=r
        self.order.insert(i,u)
        self.log.append(i)
        return u

def run(m,phases,first):
    from bisect import bisect_left
    a=hereditary(m,2)
    h=height(a)
    line=Line()
    d0=line.put(None,None)
    d1=line.put(None,d0)
    d2=line.put(None,d1)
    zero=line.put(None,d2)
    names={z:zero}
    keys=[z]
    def install(x,edits):
        if x in names: return names[x]
        install(x[:-1],edits)
        target=install(x[-1],edits)
        i=bisect_left(keys,x)
        anchor=names[keys[i]] if i<len(keys) else None
        names[x]=len(line.order)+len(edits)
        keys.insert(i,x)
        edits.append((anchor,target,names[x]))
        return names[x]
    edits=[]
    xa=install(a,edits)
    for y,p,u in edits: assert line.put(y,p)==u
    anchor=line.put(None,xa)
    spare=[line.put(None,d2) for _ in range(h+6)]
    n=len(line.order)
    # Before play all greedy arrows are to immediate predecessors.
    line.greedy = dict(zip(line.order[1:],line.order))
    last=None
    ticks=0
    for i in range(phases):
        if not a: break
        a=step(a,i+3)
        edits=[]
        cut=install(a,edits)
        assert len(edits)<=i+3+h
        tasks=iter(edits)
        rem=len(edits)
        newleft=None
        future=[]
        def work():
            nonlocal rem,newleft
            if rem:
                y,p,u=next(tasks)
                assert y is not None
                # install() assigned temporary IDs in order. Remap them to
                # actual IDs after interleaving work with marked insertions.
                real=line.put(trans.get(y,y),trans.get(p,p))
                trans[u]=real
                rem-=1
            elif newleft is None:
                newleft=line.put(anchor,trans.get(cut,cut))
            elif len(future)<len(spare)+1:
                future.append(line.put(anchor,d2))
            else:
                line.put(d2,d0)   # harmless padding
        trans={}
        for parent in reversed(spare):
            for pointer in (d1,d0):
                # The continuing child may arrive either first or second.
                j=len(line.order)
                if first(ticks):
                    parent=line.put(parent,pointer)
                    work()
                    other=j+1
                else:
                    work()
                    parent=line.put(parent,pointer)
                    other=j
                assert line.order.index(other)<line.order.index(parent)
                if last is not None: assert line.rank[parent]<line.rank[last]
                last=parent
                ticks+=1
        # Only the fresh tokens of the ordinal dictionary need remapping.
        for x,u in names.items():
            if u in trans: names[x]=trans[u]
        assert not rem and newleft is not None and len(future)==len(spare)+1
        anchor,spare=newleft,future
    assert len(line.order)==n+2*ticks
    assert all(i<n+j for j,i in enumerate(line.log[n:]))
    replay(n,line.log[n:],first)
    return n,ticks

def start(n):
    return (0,)+tuple(range(n-1))

def insert(a,i):
    assert 0<i<len(a) and a[i]>0
    return a[:i]+(a[i]-1,)+tuple(x+(x>=i) for x in a[i:])

def replay(n,log,first):
    # Gap positions alone, without auxiliary arrows or ordinal annotations.
    a=start(n)
    limit=n-1
    for t in range(0,len(log),2):
        i,j=log[t:t+2]
        assert i<=limit and j<=limit+1
        a=insert(insert(a,i),j)
        limit=i+(j<=i) if first(t//2) else j
        assert limit==max(i+(j<=i),j)

def H(n):
    return (n-1)*(n-2)//2

@cache
def blind(a):
    # The prefix through the retained token suffices on the next round.
    best=0
    for i in range(2,len(a)):
        if not a[i]: continue
        b=insert(a,i)
        for j in range(2,len(b)):
            if not b[j]: continue
            c=insert(b,j)
            best=max(best,1+blind(c[:min(i,j)+1]))
    return best

def check_capacity():
    @cache
    def L(a):
        return max((1+L(insert(a,i)[:i+1]) for i in range(2,len(a)) if a[i]),default=0)
    states={start(n) for n in range(3,7)}
    for _ in range(4):
        for a in states:
            assert L(a)==sum(a)
        states={insert(a,i) for a in states for i in range(2,len(a)) if a[i]}
    for n in range(2,9):
        assert blind(start(n))==H(n)

def candidate(n,s,k,chosen):
    # Test the offline witness for each possible selected root.
    a=start(n)
    C,D=2,3
    for _ in range(s):
        a=insert(a,C)
        C+=1
        D+=1
    if n==4:
        for i in range(k):
            j=D if i<=chosen else mark
            a=insert(a,j)
            if i==chosen: mark=j
            if i>chosen: mark+=1
            D+=1
        assert sum(a[:mark+1])>=s*k+2
    else:
        assert n==5 and s==0
        E=4
        r=(k+2)//2-1
        for i in range(k):
            if i==chosen:
                j=E
                mark=j
            elif r:
                j=C
                r-=1
            else:
                j=D
            a=insert(a,j)
            if i>chosen: mark+=1
            C+=int(j<=C)
            D+=int(j<=D)
            E+=1
        assert sum(a[:mark+1])>=(k+2)**2//4+3

def demand(k):
    return 1+(k+1)**2//4

def latest(n,depth):
    # Exhaust all root histories still meeting every possible stop demand.
    states={start(n)}
    for k in range(1,depth+1):
        new=set()
        for a in states:
            for j in range(2,len(a)):
                if a[j]:
                    b=insert(a,j)
                    if sum(b[:j+1])>=demand(k):
                        new.add(b)
        if not new: return k-1
        states=new
    return depth

def stages(limit):
    # Independent optimization over batches in increasing original gaps.
    # For fixed number of requests, retain only largest prefix capacity.
    states={0:0}
    for r in range(1,limit+1):
        nxt={}
        for old,f in states.items():
            new=old
            v=f
            while True:
                nxt[new]=max(nxt.get(new,0),v+r+old)
                new+=1
                v+=r-1+old
                if v<demand(new): break
        states=nxt
        assert max(states)==2*3**(r-1)-2*r
        print('Latest-root game, initial tokens',r+2,'maximum roots',max(states))

if __name__=='__main__':
    check_step()
    check_capacity()
    for k in range(1,27):
        for chosen in range(k):
            for s in range(1,8):
                candidate(4,s,k,chosen)
            candidate(5,0,k,chosen)
    assert [latest(n,13) for n in (3,4,5)]==[0,2,12]
    stages(7)
    for m in [1,2,3,4,16,255,65535]:
        results={run(m,10,mode) for mode in (
            lambda t: False,lambda t: True,lambda t: t%2,
            lambda t: (t*t+7*t+3)%13<6)}
        assert len(results)==1
        print('Announced game, input',m,'(setup, rounds checked)',results.pop())
    print('All checks passed.')
