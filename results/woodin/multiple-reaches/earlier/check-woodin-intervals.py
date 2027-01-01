# Provenance. Imported 2026-12-31. Source: branch cardinals/woodin-multiple-reaches, commit ec225533b749, path jobs/2026-12-26-woodin-multiple-reaches/earlier/check-woodin-intervals.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Finite checks for woodin-intervals.md, Python 3.10+, no dependencies."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
from random import Random

@cache
def T(i, j, h):
    return 0 if h <= 0 else 1 + sum(T(s,i,h-1) for s in range(1,j+1))

def formula(i,j,h):
    return sum(comb(i-1+r//2,r//2)*comb(j-1+(r+1)//2,(r+1)//2)
               for r in range(h))

def bound(p,q,k):
    return p+q-1+sum(max(T(i,j,k-1), T(j,i,k-1))
                     for i in range(1,p+1) for j in range(1,q+1))

@cache
def potential(X,Y):
    base=sum(a>0 for a in X+Y)-int(min(X+Y)>0)
    return base + sum(max(T(j,i,a-1), T(i,j,b-1))
                      for i,a in enumerate(X,1) for j,b in enumerate(Y,1))

def step(X,Y,i,j):
    a,b=X[i],Y[j]
    def update(U,r,t):
        return tuple(max(0 if r==h else x,t-1) for h,x in enumerate(U))
    return update(X,i,b),update(Y,j,a)

def actions(X,Y):
    for i,a in enumerate(X):
        if i and a==X[i-1]: continue
        for j,b in enumerate(Y):
            if not (a or b) or (j and b==Y[j-1]): continue
            U,V=step(X,Y,i,j)
            yield tuple(sorted(U)),tuple(sorted(V))

@cache
def dp(X,Y):
    return max((1+dp(U,V) for U,V in actions(X,Y)),default=0)

def test_potential():
    moves=cases=0
    for p,q in product(range(1,5),repeat=2):
        for h in range(13):
            assert T(p,q,h)==formula(p,q,h)
        for k in range(1,6):
            assert dp((k,)*p,(k,)*q)==bound(p,q,k)
            cases+=1
        for X in combinations_with_replacement(range(6),p):
            for Y in combinations_with_replacement(range(6),q):
                old=potential(X,Y)
                for U,V in actions(X,Y):
                    assert potential(U,V)<old
                    moves+=1
    return moves,cases

def witness(p,q,k):
    out=[(0,0)]*k
    def expand(side,i,j,h):
        # Slots 0,...,i-1 on the firing side include the new blank.
        # The other side currently has j blank slots.
        out.append((i-1,0) if side==0 else (0,i-1))
        if h>1:
            for r in range(1,j+1):
                expand(1-side,r,i,h-1)
    used=[1,1]
    for i,side in sorted([(i,0) for i in range(2,p+1)]+[(i,1) for i in range(2,q+1)]):
        used[side]=i
        expand(side,i,used[1-side],k)
    assert len(out)==bound(p,q,k)
    return tuple(out)

def actual(word,k,free):
    """Use first hits between two endpoints. The latest legal upper end suffices."""
    n=len(word)
    sets=[set(),set()]
    for r in range(k):
        new=[set(),set()]
        for s in (0,1):
            prev=sets[1-s]
            lo=prev|{-1} if free or not r else prev
            hi=n if free or not r else max(prev)
            for left in lo:
                seen=set()
                for t in range(left+1,hi):
                    letter=word[t][s]
                    if letter not in seen:
                        seen.add(letter)
                        new[s].add(t)
        sets=[old|add for old,add in zip(sets,new)]
    return set.union(*sets)

def fast(word,p,q,k):
    X,Y=(k,)*p,(k,)*q
    seen=set()
    for t,(i,j) in enumerate(word):
        if X[i] or Y[j]: seen.add(t)
        X,Y=step(X,Y,i,j)
    return seen

def test_searches():
    words=examples=0
    for n in range(1,8):
        for w in product(((0,0),(0,1),(1,0),(1,1)),repeat=n):
            for k in range(1,5):
                assert fast(w,2,2,k)==actual(w,k,True)
                assert len(actual(w,k,False))<=k+2
                words+=1
    for k in range(1,31):
        sharp=tuple([(0,0)]*k+[(1,0),(0,1)])
        assert len(actual(sharp,k,False))==k+2
        for p,q in [(1,1),(2,2),(1,3),(2,3),(3,2),(3,3)]:
            if k>10 and p+q>4: continue
            w=witness(p,q,k)
            assert len(fast(w,p,q,k))==len(w)
            if len(w)<=300: assert len(actual(w,k,True))==len(w)
            examples+=1
    return words,examples

# Finite periodic algebras, true composition of the child maps.
@cache
def paths(B):
    seq=[tuple(range(B))]
    children=[]
    for s in seq:
        pair=[]
        for b in (0,1):
            t=tuple(s[(2*i+b)%B] for i in range(B))
            if t not in seq: seq.append(t)
            pair.append(seq.index(t))
        children.append(pair)
    return seq,children

def orbit(w,B):
    return [bytes(w[j+t] for j in range(0,len(w),B) for t in p) for p in paths(B)[0]]

def first(w):
    return max(0,w.find(b'\x01'))

def hit(w,a,b):
    return max(0,w.find(b'\x01',a+1,b))

def signature(w,B):
    """Complete pointwise data on a superset of term values at each node.

    Each child data table includes C/R and the parent table has all possible
    J results for endpoints from each child. Record order by global ranks.
    """
    W=orbit(w,B)
    children=paths(B)[1]
    sets=[{0,1,first(v)} for v in W]
    outputs=[[] for _ in W]
    for h in reversed(range(len(W))):
        for b in range(2):
            a,c=children[h][b],children[h][1-b]
            keys=sorted(sets[a])
            results=[hit(W[c],i,j) for i in keys for j in keys]
            outputs[h].extend(results)
            sets[h].update(results)
        if h in children[h]:
            assert sets[h]=={0,1,first(W[h])}
    ranks=[{v:t for t,v in enumerate(sorted(S))} for S in sets]
    sig=tuple((ranks[i][first(v)],tuple(v[t] for t in sorted(sets[i])),
               tuple(ranks[i][t] for t in outputs[i])) for i,v in enumerate(W))
    blocks=sorted({t//B for S in sets for t in S})
    return sig,blocks

def test_periodic():
    rng=Random(941)
    compressed=0
    for B in [2,4,8,16,32]:
        for _ in range(100):
            n=4*B*B.bit_length()+1
            w=bytearray(n*B)
            for i in range(B):
                for _ in range(2):
                    w[B*rng.randrange(n)+i]=1
            w=bytes(w)
            sig,keep=signature(w,B)
            assert len(keep)<=4*B*B.bit_length()
            compressed_word=b''.join(w[j*B:j*B+B] for j in keep)
            assert signature(compressed_word,B)[0]==sig
            compressed+=1
    # For B=2 compress to block 0, the later first block, and one earlier hit.
    # Check the entire signature after retaining exactly three blocks.
    total=0
    for n in range(4,8):
        for w in product((0,1),repeat=2*n):
            u=bytes(w)
            sig,keep=signature(u,2)
            assert len(keep)<=3
            if len(keep)<3:
                keep=keep+[i for i in range(n) if i not in keep][:3-len(keep)]
            v=b''.join(u[j*2:j*2+2] for j in sorted(keep))
            assert signature(v,2)[0]==sig
            total+=1
    return compressed,total

def test_single_challenge():
    """Test the two source identities and every possible target answer on ones."""
    words=replies=0
    for B in (2,4,8):
        for a in range(1,16//B+1):
            N=a*B
            for w in product((0,1),repeat=N):
                word=bytes(w)
                words_at_nodes=orbit(word,B)
                _,left,right=words_at_nodes[:3]
                assert first(right)<N-1
                assert not hit(left,0,first(right)) or hit(right,0,N-1)
                # Evaluate the nested search down the all-left path, bottom up.
                lchild=paths(B)[1]
                left_path=[0]
                for _ in range(N-2):
                    left_path.append(lchild[left_path[-1]][0])
                # Compute the entire list t_0,...,t_(N-1) at the root.
                seq=[0]
                for i in reversed(left_path):
                    r=words_at_nodes[lchild[i][1]]
                    seq=[0]+[hit(r,x,N-1) for x in seq]
                assert not all(x<y for x,y in zip(seq,seq[1:]+[N-1]))
                words+=1
            for c in range(a+1,a+10):
                # Each block in this parent has even bits 1, odd bits 0,
                # except in the last block, where all bits are 1.
                v=bytes([1,0]*(B//2)*(c-1)+[1]*B)
                _,left,right=orbit(v,B)[:3]
                assert left==bytes([1]*(c*B)) and hit(left,0,first(right))==1
                for u in range(c*B):
                    seq=[0]
                    for _ in range(N-1):
                        seq.append(hit(left,seq[-1],u))
                    assert (not hit(right,0,u)
                            or all(x<y for x,y in zip(seq,seq[1:]+[u])))
                    replies+=1
    return words,replies

def test_one_direction():
    """Stress the deletion construction of 9.2, the late-hit/no-hit case."""
    rng=Random(2187)
    cases=0
    def diagonal(bits):
        return bytes(b for a in bits for b in (a,a))
    def delete_block(w,i):
        return w[:2*i]+w[2*i+2:]
    def shift(t,i):
        return t+2*(t>=2*i)
    for q in (1,2,3,5,10,20):
        s=q+3
        a=(s+1)**2
        for _ in range(30):
            x=bytes(2*(a-1))+bytes([rng.randrange(2)]*2)
            y=bytes(2)+x
            S={0,1,first(x)}|{rng.randrange(2*a) for _ in range(q)}
            blocked={i//2 for i in S}
            start=next(i for i in range(a-s) if blocked.isdisjoint(range(i,i+s)))
            insertions=range(start,start+s+1)
            for i in insertions:
                assert delete_block(y,i)==x
                assert all(shift(t,i)==shift(t,start) for t in S)
            for _ in range(10):
                z=diagonal([int(rng.random()<rng.choice([0.008,0.07,0.3]))
                            for _ in range(a+1)])
                w=bytes(c for pair in zip(y[::2],z[::2]) for c in pair)
                pairs=[(l,h) for l in S for h in S if l<h]
                out=[hit(z,shift(l,start),shift(h,start)) for l,h in pairs]
                avoid={t//2 for t in out+[first(w)]}
                assert len(avoid)<=s
                i=next(j for j in insertions if j not in avoid)
                assert shift(first(delete_block(w,i)),i)==first(w)
                right=delete_block(z,i)
                assert [shift(hit(right,l,h),i) for l,h in pairs]==out
                cases+=1
    return cases

if __name__=="__main__":
    if not __debug__: raise SystemExit("Use Python with assertions enabled.")
    print("Potential decreases and exact longest-path checks:",test_potential())
    print("Interval checks and extremal constructions:",test_searches())
    print("Periodic random and exhaustive checks:",test_periodic())
    print("One challenge, source words and target replies:",test_single_challenge())
    print("One-way deletion cases:",test_one_direction())
    print("Binary free-end maxima:",[bound(2,2,k) for k in range(1,11)])
