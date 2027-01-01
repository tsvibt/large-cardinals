# Provenance. Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/check-arrow-insertion.py in the project's private working repository.
# Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks of the arrow insertion argument. Python 3.10+, no packages."""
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

def run(m,phases):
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
                work()
                parent=line.put(parent,pointer)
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
    replay(n,line.log[n:])
    return n,ticks

def options(arrows,limit):
    # limit is the current position of the preceding mark (or len).
    for i in range(1,limit+1):
        if i>=len(arrows) or not arrows[i]: continue
        yield i,arrows[:i]+(arrows[i]-1,)+tuple(x+(x>=i) for x in arrows[i:])

@cache
def one(arrows,limit):
    return max((1+one(a,i) for i,a in options(arrows,limit)),default=0)

def check_single():
    # One insertion per round. No appending.
    for n in range(1,10):
        assert one((0,)+tuple(range(n-1)),n)==(n-1)*(n-2)//2


@cache
def two(a):
    # After a mark, only the prefix ending at that mark can matter.
    # A work move to its right would change nothing there. If a mark
    # is possible, doing the work move at its gap keeps it possible.
    best = 0
    for j,b in options(a,len(a)):
        for i,c in options(b,len(b)):
            best = max(best,1+two(c[:i+1]))
    return best

def replay(n,log):
    # Independently replay just the chosen gaps, using the maximal rule.
    # Goal positions update when the work step moves the old mark right.
    a=(0,)+tuple(range(n-1))
    end=n
    for j,i in enumerate(log):
        if j%2: assert i<=end
        elif i<=end: end+=1
        assert 0<i<len(a) and a[i]>0
        a=a[:i]+(a[i]-1,)+tuple(v+(v>=i) for v in a[i:])
        if j%2: end=i


def feedback():
    """Exact enumeration. Requests are 1-based parent indices, 0 = root."""
    def count(requests,first):
        states=[((0,0,1,2),(),())]
        counts=[]
        for r in requests:
            following=[]
            for a,labels,history in states:
                limit=labels[r-1] if r else len(a)-1
                for j,b in options(a,limit):
                    if not labels and j!=first: continue
                    new=tuple(x+(x>=j) for x in labels)+(j,)
                    following.append((b,new,history+(j,)))
            states=following
            counts.append(len(states))
        return counts,[w for a,labels,w in states]
    short=(0,1)
    long=(0,0,2,2,4,5,6)
    assert count(short,2)[0]==[1,0]
    assert count(short,3)[0]==[1,2]
    assert count(long,2)==([1,2,2,5,6,4,1],[(2,4,4,5,5,4,3)])
    assert count(long,3)==([1,3,4,10,9,3,0],[])

if __name__=='__main__':
    check_step()
    check_single()
    feedback()
    assert [two((0,)+tuple(range(n-1))) for n in range(1,5)]==[0,0,1,5]
    for m in (1,2,3,4,5,7,8,15,16,31,64,255,256,65535):
        n,t=run(m,14)
        print(f'input {m:5}, setup {n:3} tokens, verified {t:4} rounds')
    print('All finite checks passed.')
